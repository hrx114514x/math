import Suite.PPTV22ExactPath

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+1)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "Maps" => DependentBlockMaps H

theorem dependentBlockPow_zero_too_far (G : Maps)
    (hz : ∀ i j : Fin (m+1), i.val+1<j.val → G i j=0) (n : ℕ) :
    ∀ i j : Fin (m+1), i.val+(n+1)<j.val → dependentBlockPow H G n i j=0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    intro i j h
    rw [dependentBlockPow]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : i.val+(n+1)<l.val
    · simp [ih i l hl]
    · have hlj : l.val+1<j.val := by omega
      simp [hz l j hlj]

/-- The unique fastest path is precisely the ordered forward composition. -/
theorem dependentBlockPow_unique_forward (G : Maps)
    (hz : ∀ i j : Fin (m+1), i.val+1<j.val → G i j=0) (n : ℕ)
    (i l j : Fin (m+1)) (hl : l.val=i.val+(n+1)) (hj : j.val=l.val+1) :
    dependentBlockPow H G (n+1) i j = (G l j).comp (dependentBlockPow H G n i l) := by
  rw [dependentBlockPow]
  apply Finset.sum_eq_single l
  · intro k _ hkl
    by_cases hk : l.val<k.val
    · simpa only [dependentBlockPow_zero_too_far H G hz n i k (by omega),LinearMap.comp_zero]
    · have hne : k.val ≠ l.val := fun e => hkl (Fin.ext e)
      have hkj : k.val+1 < j.val := by omega
      simp [hz k j hkj]
  · simp

#print axioms dependentBlockPow_unique_forward
end
end LeanSuite.PPTSlot
