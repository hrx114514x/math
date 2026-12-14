import Suite.PPTV22Corner

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "Maps" => DependentBlockMaps H

theorem dependentBlockPow_prepend (F : Maps) (n : ℕ) (i j : I) :
    dependentBlockPow H F (n+1) i j =
      ∑ l,(dependentBlockPow H F n l j).comp (F i l) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    calc
      _ = ∑ l, (F l j).comp (dependentBlockPow H F (n+1) i l) := rfl
      _ = ∑ l, (F l j).comp (∑ k, (dependentBlockPow H F n k l).comp (F i k)) :=
        Finset.sum_congr rfl (fun l _ => by rw [ih i l])
      _ = ∑ k, ∑ l, ((F l j).comp (dependentBlockPow H F n k l)).comp (F i k) := by
        apply LinearMap.ext
        intro X
        simp only [LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply LinearMap.ext
        intro X
        simp only [dependentBlockPow,LinearMap.sum_apply,LinearMap.comp_apply]

#print axioms dependentBlockPow_prepend
end
end LeanSuite.PPTSlot
