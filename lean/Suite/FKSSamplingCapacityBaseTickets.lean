import Suite.FKSSamplingCapacityCutWeights

namespace FKS
open scoped BigOperators
noncomputable section

/-- Contiguous base atoms have exactly the input ticket masses before
and after any later singleton refinement. -/
def capacityBaseTicket (n : ℕ) (w : ℕ→ℕ) (r : ℕ) : ℕ :=
  if h : r<capacityTicketPrefix w n then (capacity_ticket_prefix_cover w n r h).choose else 0

theorem capacity_base_ticket_spec (n : ℕ) (w : ℕ→ℕ) (r : ℕ)
    (h : r<capacityTicketPrefix w n) :
    capacityBaseTicket n w r<n ∧
    r∈Finset.Ico (capacityTicketPrefix w (capacityBaseTicket n w r))
      (capacityTicketPrefix w (capacityBaseTicket n w r+1)) := by
  rw [capacityBaseTicket,dif_pos h]
  exact (capacity_ticket_prefix_cover w n r h).choose_spec

theorem capacity_base_ticket_iff (n : ℕ) (w : ℕ→ℕ) (r i : ℕ)
    (h : r<capacityTicketPrefix w n) (in' : i<n) :
    capacityBaseTicket n w r=i ↔
      r∈Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w (i+1)) := by
  have spec := (capacity_base_ticket_spec n w r h).2
  exact ⟨fun eq=>eq ▸ spec,fun I=>capacity_ticket_prefix_separate w r _ i spec I⟩

theorem capacity_base_ticket_exact (n : ℕ) (w : ℕ→ℕ) (i : ℕ) (hi : i<n) :
    (((Finset.range (capacityTicketPrefix w n)).filter
      (fun r=>capacityBaseTicket n w r=i)).card)=w i := by
  classical
  have E : (Finset.range (capacityTicketPrefix w n)).filter
      (fun r=>capacityBaseTicket n w r=i)=
      Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w (i+1)) := by
    ext r
    constructor
    · intro J
      obtain ⟨R,Q⟩:=Finset.mem_filter.mp J
      exact (capacity_base_ticket_iff n w r i (Finset.mem_range.mp R) hi).mp Q
    · intro J
      have R : r<capacityTicketPrefix w n := (Finset.mem_Ico.mp J).2.trans_le
        (capacity_ticket_prefix_mono w (Nat.succ_le_of_lt hi))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr R,(capacity_base_ticket_iff n w r i R hi).mpr J⟩
  rw [E,Nat.card_Ico,capacity_ticket_prefix_succ]
  omega

def capacityBaseCuts (n : ℕ) (w : ℕ→ℕ) : Finset ℕ :=
  ((Finset.range n).image (capacityTicketPrefix w)).filter (·<capacityTicketPrefix w n)

theorem capacity_base_cuts_card (n : ℕ) (w : ℕ→ℕ) : (capacityBaseCuts n w).card≤n := by
  unfold capacityBaseCuts
  exact Finset.card_filter_le _ _ |>.trans (Finset.card_image_le.trans_eq (Finset.card_range _))

theorem capacity_base_cuts_zero (n : ℕ) (w : ℕ→ℕ) (D0 : 0<capacityTicketPrefix w n) :
    0∈capacityBaseCuts n w := by
  have n0 : 0<n := by
    by_contra! Z
    obtain rfl : n=0 := by omega
    simpa [capacityTicketPrefix] using D0
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr n0,
    by simp [capacityTicketPrefix]⟩,D0⟩

theorem capacity_base_cuts_const (n : ℕ) (w : ℕ→ℕ) (r s : ℕ)
    (rs : r≤s) (sD : s<capacityTicketPrefix w n)
    (Z : ∀ c∈capacityBaseCuts n w,¬(r<c∧c≤s)) :
    capacityBaseTicket n w r=capacityBaseTicket n w s := by
  have R := capacity_base_ticket_spec n w r (rs.trans_lt sD)
  have S := capacity_base_ticket_spec n w s sD
  have A := Finset.mem_Ico.mp R.2
  have B := Finset.mem_Ico.mp S.2
  rcases lt_trichotomy (capacityBaseTicket n w r) (capacityBaseTicket n w s) with H|H|H
  · let j := capacityBaseTicket n w s
    have C : capacityTicketPrefix w j∈capacityBaseCuts n w := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr S.1,rfl⟩,B.1.trans_lt sD⟩
    have rr : r<capacityTicketPrefix w j := A.2.trans_le
      (capacity_ticket_prefix_mono w (Nat.succ_le_of_lt H))
    exact (Z _ C ⟨rr,B.1⟩).elim
  · exact H
  · have s_lt := B.2.trans_le (capacity_ticket_prefix_mono w (Nat.succ_le_of_lt H))
    exact (not_le_of_gt s_lt) (A.1.trans rs) |>.elim

theorem capacity_base_high_prefix (n a : ℕ) (w : ℕ→ℕ)
    (an : a≤n) (r : ℕ) (H : r<capacityTicketPrefix w a) : capacityBaseTicket n w r<a := by
  have S := capacity_base_ticket_spec n w r (H.trans_le (capacity_ticket_prefix_mono w an))
  by_contra! N
  have M := capacity_ticket_prefix_mono w N
  exact (not_le_of_gt H) (M.trans (Finset.mem_Ico.mp S.2).1)

#print axioms capacity_base_ticket_exact
#print axioms capacity_base_cuts_const
#print axioms capacity_base_high_prefix
end
end FKS
