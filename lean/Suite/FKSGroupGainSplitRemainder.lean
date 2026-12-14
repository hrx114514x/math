import Suite.FKSGroupGainForestFee

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable
variable {V E C I : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C] [Fintype I]
variable {ed : E→Finset V} {label : E→C}

def RetainedStarCatalogue.gainLiveDropFee
    (B : RetainedStarCatalogue ed label) (x : E→ℝ) (keep : E→Prop) (t : Finset E)
    (j : {c // c∈B.stars}) : ℝ :=
  if B.creditData.active t j.1 then 26*(∑ e∈B.gainStarDrop j keep,edgeMass ed x e.1) else 0

/-- Robust nonexceptional residual cleanly separates the actual
deletion fees from the genuine restricted star cost. -/
theorem RetainedStarCatalogue.gain_indexed_remainder_split
    (B : RetainedStarCatalogue ed label) (x : E→ℝ)
    (sample : I→Finset E) (keep : I→E→Prop) (exceptional : I→Bool)
    (cover : I→E→E) (t : I) (ht : exceptional t=false) :
    B.gainIndexedAdaptiveRemainder x sample keep exceptional cover t =
      ∑ j : {c // c∈B.stars},
        (B.gainLiveDropFee x (keep t) (sample t) j+B.gainLiveResidual (keep t) (sample t) (cover t) j) := by
  unfold RetainedStarCatalogue.gainIndexedAdaptiveRemainder
    RetainedStarCatalogue.gainLiveDropFee RetainedStarCatalogue.gainLiveResidual
  refine Finset.sum_congr rfl fun j _=>?_
  split
  · rename_i hActive
    simp only [ht,Bool.false_eq_true,if_false,if_pos hActive]
    split
    · rename_i hFour
      rfl
    · rename_i hFour
      rw [add_zero]
  · rename_i hActive
    simp only [if_neg hActive,add_zero]

#print axioms RetainedStarCatalogue.gain_indexed_remainder_split
end
end FKS
