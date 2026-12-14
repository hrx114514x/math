import Suite.PPTV15DependentBlockPowers
import Suite.PPTV15SeparablePrecompose
import Suite.PPTV15ChoiPSD

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+1)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "Maps" => DependentBlockMaps H
local notation "J" => PPTChoi.choi

theorem dependentBlockPow_psd (G : Maps) (h : ∀ i j, (J (G i j)).PosSemidef) (n : ℕ) :
    ∀ i j, (J (dependentBlockPow H G n i j)).PosSemidef := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i j
    rw [dependentBlockPow_choi_succ]
    have sub (s : Finset (Fin (m+1))) :
        (∑ l ∈ s,entryContract (J (dependentBlockPow H G n i l)) (J (G l j))).PosSemidef := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
      | insert l s hs hs' =>
        rw [Finset.sum_insert hs]
        exact (entryContract_psd _ _ (ih i l) (h l j)).add hs'
    exact sub Finset.univ

/-- Every typed corner at too short a distance to be all-forward is EB.
This includes every corner after more steps than the path length. -/
theorem dependentBlockPow_separable_off_distance (G : Maps)
    (h : ∀ i j, (J (G i j)).PosSemidef)
    (eb : ∀ i j : Fin (m+1), j.val ≠ i.val+1 → productSeparable (J (G i j))) (n : ℕ) :
    ∀ i j : Fin (m+1), j.val ≠ i.val+(n+1) →
      productSeparable (J (dependentBlockPow H G n i j)) := by
  induction n with
  | zero => exact eb
  | succ n ih =>
    intro i j far
    rw [dependentBlockPow_choi_succ]
    refine productSeparable_sum_finite Finset.univ _ (fun l _ => ?_)
    by_cases hlj : j.val=l.val+1
    · have hl : l.val≠i.val+(n+1) := fun he => far (by omega)
      exact productSeparable_entryContract_right _ _ (ih i l hl) (h l j)
    · exact productSeparable_entryContract_left _ _
        (dependentBlockPow_psd H G h n i l) (eb l j hlj)

#print axioms dependentBlockPow_separable_off_distance
end
end LeanSuite.PPTSlot
