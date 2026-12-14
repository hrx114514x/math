import Suite.FKSSamplingCapacityBaseTickets

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- Real prefix scan on occupied ticket intervals. Third component is
the number of visited slot entries; the running prefix is not recomputed. -/
def capacityTicketScan (w : ℕ→ℕ) (r : ℕ) : ℕ→ℕ→ℕ→Option ℕ × ℕ
  | 0,_,_ => (none,0)
  | fuel+1,i,a =>
    let b := a+w i
    if r<b then (some i,1)
    else let v := capacityTicketScan w r fuel (i+1) b
         (v.1,v.2+1)

theorem capacity_ticket_scan_visits (w : ℕ→ℕ) (r k i a : ℕ) :
    (capacityTicketScan w r k i a).2≤k := by
  induction k generalizing i a with
  | zero => simp [capacityTicketScan]
  | succ k ih =>
    simp only [capacityTicketScan]
    split
    · omega
    · exact Nat.succ_le_succ (ih _ _)

theorem capacity_ticket_scan_correct (w : ℕ→ℕ) (r k i : ℕ)
    (hra : capacityTicketPrefix w i≤r) (hrb : r<capacityTicketPrefix w (i+k)) :
    ∃ j, (capacityTicketScan w r k i (capacityTicketPrefix w i)).1=some j ∧
      i≤j ∧ j < i+k ∧ r∈Finset.Ico (capacityTicketPrefix w j) (capacityTicketPrefix w (j+1)) := by
  induction k generalizing i with
  | zero => simp only [Nat.add_zero] at hrb; omega
  | succ k ih =>
    simp only [capacityTicketScan]
    split_ifs with h
    · exact ⟨i,rfl,le_rfl,by omega,Finset.mem_Ico.mpr
        ⟨hra,by rwa [capacity_ticket_prefix_succ]⟩⟩
    · have hP : capacityTicketPrefix w (i+1)=capacityTicketPrefix w i+w i :=
        capacity_ticket_prefix_succ w i
      have hl : capacityTicketPrefix w (i+1)≤r := by rw [hP]; exact Nat.le_of_not_gt h
      have hr : r<capacityTicketPrefix w (i+1+k) := by
        rw [show i+1+k=i+(k+1) by omega]; exact hrb
      obtain ⟨j,hJ,hlo,hhi,hI⟩ := ih (i+1) hl hr
      exact ⟨j,by simpa only [hP] using hJ,by omega,by omega,hI⟩

def capacityScannedBaseTicket (n : ℕ) (w : ℕ→ℕ) (r : ℕ) : ℕ :=
  (capacityTicketScan w r n 0 0).1.getD 0

theorem capacity_scanned_base_ticket_eq (n : ℕ) (w : ℕ→ℕ) (r : ℕ)
    (h : r<capacityTicketPrefix w n) :
    capacityScannedBaseTicket n w r=capacityBaseTicket n w r := by
  obtain ⟨j,E,_,hJ,R⟩ := capacity_ticket_scan_correct w r n 0
    (by simp [capacityTicketPrefix]) (by simpa using h)
  unfold capacityScannedBaseTicket
  simp only [capacityTicketPrefix,Finset.range_zero,Finset.sum_empty] at E
  rw [E]
  exact ((capacity_base_ticket_iff n w r j h (by simpa using hJ)).mpr R).symm

/-- One read and addition, one comparison, and at most one successor
per visited slot. This arithmetic budget is on input slot entries,
not on the grid denominator. -/
theorem capacity_ticket_scan_scalar_budget (w : ℕ→ℕ) (r k i a : ℕ) :
    4*(capacityTicketScan w r k i a).2≤4*k :=
  Nat.mul_le_mul_left _ (capacity_ticket_scan_visits w r k i a)

#print axioms capacity_scanned_base_ticket_eq
#print axioms capacity_ticket_scan_scalar_budget
end FKS
