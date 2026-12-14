import Suite.FKSGroupGainBasicRational
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm

namespace FKS
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
variable {E : Type} [DecidableEq E] [Fintype E]

/-- An exact uniform numerator bound for the Leibniz determinant
of any bounded integer matrix; independent of matrix signs. -/
theorem sampling_int_determinant_bound (M : Matrix E E ℤ) (B : ℕ)
    (hM : ∀ i j, |M i j|≤(B:ℤ)) :
    |M.det|≤((Fintype.card E).factorial:ℤ)*(B:ℤ)^(Fintype.card E) := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ s : Equiv.Perm E, |(Equiv.Perm.sign s : ℤ)*∏ i,M (s i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Equiv.Perm E, (B:ℤ)^(Fintype.card E) := by
      apply Finset.sum_le_sum
      intro s _
      have hs : |(Equiv.Perm.sign s : ℤ)|=1 :=
        Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign s).isUnit
      rw [abs_mul,hs,one_mul,Finset.abs_prod]
      calc
        _ ≤ ∏ _ : E,(B:ℤ) :=
          Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>hM (s i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- Every Cramer numerator has the same bound as its denominator
when the input right-hand side shares the matrix's entry bound. -/
theorem sampling_cramer_bound (M : Matrix E E ℤ) (b : E→ℤ) (B : ℕ)
    (hM : ∀ i j, |M i j|≤(B:ℤ)) (hb : ∀ i,|b i|≤(B:ℤ)) :
    |M.det|≤((Fintype.card E).factorial:ℤ)*(B:ℤ)^(Fintype.card E) ∧
      ∀ e,|Matrix.cramer M b e|≤((Fintype.card E).factorial:ℤ)*(B:ℤ)^(Fintype.card E) := by
  classical
  refine ⟨sampling_int_determinant_bound M B hM,?_⟩
  intro e
  change |(M.updateCol e b).det|≤_
  apply sampling_int_determinant_bound
  intro i j
  by_cases H : j=e
  · subst j
    simpa using hb i
  · simpa [Matrix.updateCol_apply,H,Ne.symm H] using hM i j

#print axioms sampling_int_determinant_bound
#print axioms sampling_cramer_bound
end
end FKS
