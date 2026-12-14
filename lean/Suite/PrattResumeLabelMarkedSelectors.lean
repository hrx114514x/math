import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000

/-- Finite selector identity underlying the marked cofactor transfer in
    labels.tex: choosing one present factor in each marked band exactly
    cancels the reciprocal multiplicity factors. -/
theorem pratt_marked_selector_partition {ι α : Type*} [Fintype ι]
    (A : ι→Finset α) (hA : ∀ i,(A i).Nonempty) :
    (∑ _ : (∀ i : ι,{x // x∈A i}), ∏ i : ι, 1/((A i).card:ℝ))=1 := by
  classical
  have hp (i : ι) : 0<((A i).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hA i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi]
  simp only [Fintype.card_coe,Nat.cast_prod]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  field_simp [(hp i).ne']
  
/-- Counts remaining occurrences in each band. A squarefree selected
    prime removes one occurrence, giving equality; repeats increase
    the residual denominator and hence only lower the same sum. -/
theorem pratt_marked_selector_upper {ι α : Type*} [Fintype ι]
    (A : ι→Finset α) (hA : ∀ i,(A i).Nonempty)
    (res : (∀ i : ι,{x // x∈A i})→ι→ℕ)
    (hres : ∀ w i,(A i).card≤1+res w i) :
    (∑ w : (∀ i : ι,{x // x∈A i}),∏ i : ι, 1/((1+res w i:ℕ):ℝ))≤1 := by
  classical
  calc
    _ ≤ ∑ _ : (∀ i : ι,{x // x∈A i}), ∏ i : ι, 1/((A i).card:ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      apply Finset.prod_le_prod
      · intro i hi
        exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · intro i hi
        have H₁ : 0<((A i).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hA i)
        have H₂ : ((A i).card:ℝ)≤((1+res w i:ℕ):ℝ) := by exact_mod_cast hres w i
        exact one_div_le_one_div_of_le H₁ H₂
    _ = _ := pratt_marked_selector_partition A hA

#print axioms pratt_marked_selector_partition
#print axioms pratt_marked_selector_upper
end
end Pratt
