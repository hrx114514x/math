import Suite.FKSGroupCapacityFill

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {U P : Type} [DecidableEq U] [DecidableEq P] [Fintype U] [Fintype P]

def probabilitySlotUsed (cloned : P→Finset U) (p : Finset P→ℝ) (u : U) : ℝ :=
  ∑ m, if u∈m.biUnion cloned then p m else 0

/-- In an actual matching law the events of using one fixed physical
slot via different pieces are mutually exclusive. -/
theorem probabilitySlotUsed_eq_marginals (cloned : P→Finset U) (p : Finset P→ℝ)
    (hp : Law cloned p) (u : U) :
    probabilitySlotUsed cloned p u = ∑ e ∈ Finset.univ.filter (fun e => u∈cloned e),marginal p e := by
  classical
  unfold probabilitySlotUsed
  simp only [marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hp0 : p m=0
  · simp [hp0]
  have hp' : 0<p m := lt_of_le_of_ne (hp.1 m) (Ne.symm hp0)
  have hm := hp.2.2 m hp'
  by_cases H : u∈m.biUnion cloned
  · obtain ⟨e,he,heu⟩ := Finset.mem_biUnion.mp H
    have HE : e∈Finset.univ.filter (fun e => u∈cloned e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,heu⟩
    rw [if_pos H,Finset.sum_eq_single_of_mem e HE,if_pos he]
    intro f hf hne
    apply if_neg
    intro hfm
    exact Finset.disjoint_left.mp (hm f hfm e he hne) (Finset.mem_filter.mp hf).2 heu
  · rw [if_neg H]
    symm
    apply Finset.sum_eq_zero
    intro e he
    apply if_neg
    intro hem
    exact H (Finset.mem_biUnion.mpr ⟨e,hem,(Finset.mem_filter.mp he).2⟩)

/-- Fractional-slot use probability is bounded by its fractional load
whenever the rounding only shrinks every piece's mass. -/
theorem probabilitySlotUsed_le_load (cloned : P→Finset U) (p : Finset P→ℝ)
    (hp : Law cloned p) (u : U) (w : P→ℝ) (limit : ℝ)
    (hm : ∀ e,marginal p e≤w e)
    (hload : (∑ e ∈ Finset.univ.filter (fun e => u∈cloned e),w e)≤limit) :
    probabilitySlotUsed cloned p u≤limit := by
  rw [probabilitySlotUsed_eq_marginals cloned p hp u]
  exact (Finset.sum_le_sum (fun e _ => hm e)).trans hload

theorem zero_load_slot_absent (cloned : P→Finset U) (p : Finset P→ℝ)
    (hp : Law cloned p) (u : U)
    (hu : probabilitySlotUsed cloned p u≤0) :
    ∀ m, 0<p m → u∉m.biUnion cloned := by
  intro m hpos H
  have Hsum := Finset.single_le_sum
    (f := fun n : Finset P => if u∈n.biUnion cloned then p n else 0)
    (fun n _ => by change 0≤(if u∈n.biUnion cloned then p n else 0); split <;> simp [hp.1])
    (Finset.mem_univ m)
  change (if u∈m.biUnion cloned then p m else 0) ≤ probabilitySlotUsed cloned p u at Hsum
  rw [if_pos H] at Hsum
  exact (not_le_of_gt hpos) (Hsum.trans hu)

#print axioms probabilitySlotUsed_eq_marginals
#print axioms probabilitySlotUsed_le_load
#print axioms zero_load_slot_absent
end
end FKS
