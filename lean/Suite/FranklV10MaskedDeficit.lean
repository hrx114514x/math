import Suite.FranklV10MaskedConstants
import Mathlib.Data.Finset.SDiff

namespace FranklV10MaskedDeficit
open Finset
noncomputable section
variable {I W : Type*} [DecidableEq I]

/-- The exact pointwise deficit comparison for the priority-mask proof,
given the mutual-information increment bound for the set function. -/
theorem mask_deficit_bound (D : Finset I→ℝ) (h : I→ℝ) (M V : Finset I)
    (hD : Monotone D) (hinc : ∀ i S, i∉S → D (insert i S)-D S≤h i) :
    D M≤D V+∑ i∈M\V,h i := by
  have hu (T : Finset I) (hdis : Disjoint T V) : D (T∪V)≤D V+∑ i∈T,h i := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have hni : i∉V := (Finset.disjoint_insert_left.mp hdis).1
      have hdis' := (Finset.disjoint_insert_left.mp hdis).2
      have hn : i∉T∪V := by simp [hi,hni]
      rw [insert_union,sum_insert hi]
      linarith only [hinc i (T∪V) hn,ih hdis']
  have hh := hu (M\V) disjoint_sdiff_self_left
  rw [sdiff_union_self_eq_union] at hh
  exact (hD (subset_union_left : M⊆M∪V)).trans hh


end
end FranklV10MaskedDeficit
#print axioms FranklV10MaskedDeficit.mask_deficit_bound
