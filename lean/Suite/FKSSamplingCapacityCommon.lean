import Suite.FKSSamplingCapacityScan

namespace FKS
open scoped BigOperators

def capacityCommonTicketCuts {V : Type} [Fintype V] (n : V→ℕ) (w : V→ℕ→ℕ) : Finset ℕ :=
  (Finset.univ : Finset V).biUnion (fun v=>capacityBaseCuts (n v) (w v))

/-- Common endpoint refinement for the slots of one physical edge.
Every marginal load is exact on the same integer numerator grid, and
the number of pieces is bounded by the total number of slot entries,
not by the denominator. The certified list is defined by shared cuts. -/
theorem capacity_ticket_common_slot_refinement_actual {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (D0 : 0<D) (n : V→ℕ) (w : V→ℕ→ℕ)
    (W : ∀ v,capacityTicketPrefix (w v) (n v)=D) :
    let slot (r : ℕ) (v : V) := capacityScannedBaseTicket (n v) (w v) r
    let C := capacityCommonTicketCuts n w
    C⊆Finset.range D ∧ C.card≤∑ v,n v ∧
      (∀ r∈C,0<capacityTicketNext D C r-r ∧ capacityTicketNext D C r-r≤D) ∧
      (∀ r∈C,∀ v,slot r v<n v ∧ 0<w v (slot r v)) ∧
      (∑ c∈C,((capacityTicketNext D C c-c:ℕ):ℚ))=(D:ℚ) ∧
      ∀ v u,u<n v→
        (∑ c∈C,if slot c v=u then ((capacityTicketNext D C c-c:ℕ):ℚ) else 0)=(w v u:ℚ) := by
  classical
  let slot (r : ℕ) (v : V) := capacityScannedBaseTicket (n v) (w v) r
  let B (v : V) := capacityBaseCuts (n v) (w v)
  let C := capacityCommonTicketCuts n w
  have CD : C⊆Finset.range D := by
    intro r hr
    obtain ⟨v,_,vr⟩:=Finset.mem_biUnion.mp hr
    exact Finset.mem_range.mpr ((W v) ▸ (Finset.mem_filter.mp vr).2)
  have C0 : 0∈C := by
    obtain ⟨v⟩:=‹Nonempty V›
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,capacity_base_cuts_zero _ _ ((W v).symm ▸ D0)⟩
  have Ccard : C.card≤∑ v,n v :=
    (Finset.card_biUnion_le (s:=Finset.univ) (t:=B)).trans
      (Finset.sum_le_sum (fun v _=>capacity_base_cuts_card (n v) (w v)))
  have same (r s : ℕ) (rs : r≤s) (sD : s<D) (H : ∀ k∈C,¬(r<k∧k≤s)) :
      slot r=slot s := by
    funext v
    dsimp only [slot]
    rw [capacity_scanned_base_ticket_eq (n v) (w v) r (by rw [W]; omega),
      capacity_scanned_base_ticket_eq (n v) (w v) s (by rwa [W])]
    exact capacity_base_cuts_const (n v) (w v) r s rs (by rwa [W v])
      (fun k hk=>H k (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hk⟩))
  have assigned (r : ℕ) (hr : r∈C) (v : V) : slot r v<n v ∧ 0<w v (slot r v) := by
    have N : r<capacityTicketPrefix (w v) (n v) := by rw [W]; exact Finset.mem_range.mp (CD hr)
    have A := capacity_base_ticket_spec (n v) (w v) r N
    have M := Finset.mem_Ico.mp A.2
    rw [capacity_ticket_prefix_succ] at M
    refine ⟨?_,?_⟩
    · change capacityScannedBaseTicket (n v) (w v) r<n v
      rw [capacity_scanned_base_ticket_eq (n v) (w v) r N]
      exact A.1
    · change 0<w v (capacityScannedBaseTicket (n v) (w v) r)
      rw [capacity_scanned_base_ticket_eq (n v) (w v) r N]
      omega
  refine ⟨CD,Ccard,?_,assigned,?_,?_⟩
  · intro r hr
    have hrD := Finset.mem_range.mp (CD hr)
    exact ⟨Nat.sub_pos_of_lt (capacity_ticket_next_strict hrD),
      (Nat.sub_le _ _).trans (capacity_ticket_next_cap _ _ _)⟩
  · have N := capacity_ticket_weighted_by_cut D C slot C0 CD same (fun _=>1)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using N.symm
  · intro v u hu
    have L := capacity_ticket_weighted_by_cut D C slot C0 CD same (fun g=>if g v=u then (1:ℚ) else 0)
    simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at L
    have E := capacity_base_ticket_exact (n v) (w v) u hu
    rw [W v] at E
    have EN : ((Finset.range D).filter (fun r=>slot r v=u))=
        ((Finset.range D).filter (fun r=>capacityBaseTicket (n v) (w v) r=u)) := by
      apply Finset.filter_congr
      intro r hr
      dsimp only [slot]
      rw [capacity_scanned_base_ticket_eq (n v) (w v) r (by rw [W]; exact Finset.mem_range.mp hr)]
    have El : (((Finset.range D).filter (fun r=>slot r v=u)).card:ℚ)=(w v u:ℚ) := by
      rw [EN]
      exact_mod_cast E
    simpa only [Finset.sum_filter,mul_ite,mul_zero,mul_one] using L.symm.trans El


#print axioms capacity_ticket_common_slot_refinement_actual
end FKS
