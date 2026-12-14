import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuantitativePratt
open scoped BigOperators

/-- A finite version of the manuscript’s last step from two moments to
a uniform obstruction. The weight need not be normalized. -/
theorem finite_hit_mass {ι : Type*} (W : Finset ι) (w z : ι → ℝ)
    (m K : ℝ) (hm : 0 ≤ m) (hK : 0 < K)
    (hw : ∀ i ∈ W, 0 ≤ w i) (hz : ∀ i ∈ W, 0 ≤ z i)
    (hmom : m ≤ ∑ i ∈ W, w i * z i)
    (hsecond : ∑ i ∈ W, w i * z i ^ 2 ≤ K) :
    m ^ 2 / K ≤ ∑ i ∈ W.filter (fun i => 0 < z i), w i := by
  classical
  let f : ι → ℝ := fun i => if 0 < z i then w i else 0
  have hf : ∀ i ∈ W, 0 ≤ f i := by
    intro i hi
    dsimp [f]
    split <;> simp [hw i hi]
  have hg : ∀ i ∈ W, 0 ≤ w i * z i ^ 2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hC := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (r := fun i => w i * z i)
    W hf hg (fun i hi => by
      by_cases h : 0 < z i
      · simp only [f, if_pos h]
        ring
      · have hz0 : z i = 0 := le_antisymm (le_of_not_gt h) (hz i hi)
        simp [f, hz0])
  rw [Finset.sum_filter] 
  change m ^ 2 / K ≤ ∑ i ∈ W, f i
  apply (div_le_iff₀ hK).2
  exact (pow_le_pow_left₀ hm hmom 2).trans
    (hC.trans (mul_le_mul_of_nonneg_left hsecond (Finset.sum_nonneg hf)))

#print axioms finite_hit_mass
end QuantitativePratt
