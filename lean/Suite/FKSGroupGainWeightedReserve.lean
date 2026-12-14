import Suite.FKSGroupGainInternalReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_weighted_overlap_charges_with_reserve (ed : E→Finset V) (x : E→ℝ)
    (C : E→E→ℝ) (hx : ∀ e,0≤x e) (hr : ∀ e,1≤(ed e).card)
    (hcl : ∀ e f,(ed e∩ed f).Nonempty)
    (HC : ∀ e f,C e f+C f e≤rankExcess (ed e).card (ed f).card)
    (H1 : ∀ e f,C e f+C f e≤1)
    (H0 : ∀ e f,min (ed e).card (ed f).card ≠ 2→C e f+C f e≤0) :
    Moments ed (edgeMass ed x)+
      (∑ e,∑ f,C e f*edgeMass ed x e*edgeMass ed x f)+gainInternalReserve ed x≤
        ∑ e,∑ f,overlapTerm ed x e f := by
  let C' (e f : E) := C e f+gainStaticRankReserve (ed e).card (ed f).card/2
  have HC' (e f : E) : C' e f+C' f e≤rankExcess (ed e).card (ed f).card := by
    unfold C'
    rw [gainStaticRankReserve_symm (ed e).card (ed f).card]
    unfold gainStaticRankReserve
    split
    · by_cases h : rankExcess (ed e).card (ed f).card≤1
      · rw [max_eq_right (sub_nonpos.mpr h)]
        linarith only [HC e f]
      · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
        linarith only [H1 e f]
    · rename_i h
      linarith only [H0 e f h]
  have H := weighted_overlap_charges ed x C' hx hr hcl HC'
  unfold C' at H
  simp only [add_mul,Finset.sum_add_distrib] at H
  exact (by simpa only [gainInternalReserve,add_assoc] using H)

#print axioms gain_weighted_overlap_charges_with_reserve
end
end FKS
