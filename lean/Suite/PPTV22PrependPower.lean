import Suite.PPTV22IndexedFamily

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n : ℕ} {A : Type} (H : Fin (n+1)→Type)
variable [Fintype A] [DecidableEq A] [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
variable (F : DependentBlockMaps H)
variable (G : Matrix A A ℂ→ₗ[ℂ]Matrix (H 0) (H 0) ℂ)
local notation "T" => prependTypes A H
local notation "P" => prependForwardMaps H F G
local instance : ∀ i,Fintype (T i) := prependFintype A H
local instance : ∀ i,DecidableEq (T i) := prependDecidableEq A H

theorem prepend_tozero_power (k : ℕ) (i : Fin (n+1)) :
    dependentBlockPow T P k i.succ 0 = 0 := by
  induction k with
  | zero => exact prependForwardMaps_succ_zero H F G i
  | succ k hk =>
    change (∑ l,(P l 0).comp (dependentBlockPow T P k i.succ l))=_
    rw [Fin.sum_univ_succ,hk]
    simp

theorem prepend_tail_power (k : ℕ) (i j : Fin (n+1)) :
    dependentBlockPow T P k i.succ j.succ=dependentBlockPow H F k i j := by
  induction k generalizing i j with
  | zero => exact prependForwardMaps_succ_succ H F G i j
  | succ k ih =>
    change (∑ l,(P l j.succ).comp (dependentBlockPow T P k i.succ l))=_
    rw [Fin.sum_univ_succ,dependentBlockPow]
    rw [prepend_tozero_power H F G k i,LinearMap.comp_zero,zero_add]
    exact Finset.sum_congr rfl (fun l _ => by rw [prependForwardMaps_succ_succ,ih])

theorem prepend_corner_power (k : ℕ) (j : Fin (n+1)) :
    dependentBlockPow T P (k+1) 0 j.succ=(dependentBlockPow H F k 0 j).comp G := by
  rw [dependentBlockPow_prepend,Fin.sum_univ_succ,prependForwardMaps_zero_zero,
    LinearMap.comp_zero,zero_add,Finset.sum_eq_single (0:Fin (n+1))]
  · rw [prependForwardMaps_zero_one,prepend_tail_power]
  · intro b _ hb
    rw [prependForwardMaps_zero_succ_ne H F G b hb,LinearMap.comp_zero]
  · simp

#print axioms prepend_corner_power
end
end LeanSuite.PPTSlot
