import Suite.FKSSamplingCapacityBaseTickets

namespace FKS
open scoped BigOperators
noncomputable section

/-- Common endpoint refinement for the slots of one physical edge.
Every marginal load is exact on the same integer numerator grid, and
the number of pieces is bounded by the total number of slot entries,
not by the denominator. The certified list is defined by shared cuts. -/
theorem capacity_ticket_common_slot_refinement {V : Type} [Fintype V] [Nonempty V]
    (D : ℕ) (D0 : 0<D) (n : V→ℕ) (w : V→ℕ→ℕ)
    (W : ∀ v,capacityTicketPrefix (w v) (n v)=D) :
    let slot (r : ℕ) (v : V) := capacityBaseTicket (n v) (w v) r
    ∃ C : Finset ℕ,C⊆Finset.range D ∧ C.card≤∑ v,n v ∧
      (∀ r∈C,∀ v,slot r v<n v ∧ 0<w v (slot r v)) ∧
      (∑ c∈C,((capacityTicketNext D C c-c:ℕ):ℚ))=(D:ℚ) ∧
      ∀ v u,u<n v→
        (∑ c∈C,if slot c v=u then ((capacityTicketNext D C c-c:ℕ):ℚ) else 0)=(w v u:ℚ) := by
  classical
  let slot (r : ℕ) (v : V) := capacityBaseTicket (n v) (w v) r
  let B (v : V) := capacityBaseCuts (n v) (w v)
  let C := (Finset.univ : Finset V).biUnion B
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
    exact capacity_base_cuts_const (n v) (w v) r s rs (by rwa [W v])
      (fun k hk=>H k (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hk⟩))
  have assigned (r : ℕ) (hr : r∈C) (v : V) : slot r v<n v ∧ 0<w v (slot r v) := by
    have N : r<capacityTicketPrefix (w v) (n v) := by rw [W]; exact Finset.mem_range.mp (CD hr)
    have A := capacity_base_ticket_spec (n v) (w v) r N
    have M := Finset.mem_Ico.mp A.2
    rw [capacity_ticket_prefix_succ] at M
    refine ⟨A.1,?_⟩
    change 0<w v (capacityBaseTicket (n v) (w v) r)
    omega
  refine ⟨C,CD,Ccard,assigned,?_,?_⟩
  · have N := capacity_ticket_weighted_by_cut D C slot C0 CD same (fun _=>1)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using N.symm
  · intro v u hu
    have L := capacity_ticket_weighted_by_cut D C slot C0 CD same (fun g=>if g v=u then (1:ℚ) else 0)
    simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at L
    have E := capacity_base_ticket_exact (n v) (w v) u hu
    rw [W v] at E
    have El : (((Finset.range D).filter (fun r=>slot r v=u)).card:ℚ)=(w v u:ℚ) :=
      congrArg (fun z : ℕ=>(z:ℚ)) E
    simpa only [Finset.sum_filter,mul_ite,mul_zero,mul_one] using L.symm.trans El

/-- An endpoint with one occupied slot is unsplit, independently of
the number of other endpoints and their refinements. -/
theorem capacity_ticket_unsplit_slot {V : Type} (n : V→ℕ) (w : V→ℕ→ℕ)
    (v : V) (u : ℕ) (only : ∀ k,0<w v k→k=u)
    (r : ℕ) (hr : r<capacityTicketPrefix (w v) (n v)) :
    capacityBaseTicket (n v) (w v) r=u := by
  have A := capacity_base_ticket_spec (n v) (w v) r hr
  have M := Finset.mem_Ico.mp A.2
  rw [capacity_ticket_prefix_succ] at M
  exact only _ (by omega)

#print axioms capacity_ticket_common_slot_refinement
#print axioms capacity_ticket_unsplit_slot
end
end FKS
