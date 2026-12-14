import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Source centered cross statistic. Outside each marking threshold, the
actual coincidence probability is at most 3 times the product baseline. -/
theorem good_residue_pair_bound (u v w A B C : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ 1)
    (hA : |A - w*u| ≤ u/4) (hB : |B - w*v| ≤ v/4)
    (hC : |C - v*A - u*B + w*u*v| ≤ u*v) :
    C ≤ 3*u*v := by
  have ha := (abs_le.mp hA).2
  have hb := (abs_le.mp hB).2
  have hc := (abs_le.mp hC).2
  have h₁ := mul_le_mul_of_nonneg_left ha hv
  have h₂ := mul_le_mul_of_nonneg_left hb hu
  have h₃ := mul_le_mul_of_nonneg_right hw (mul_nonneg hu hv)
  nlinarith [mul_nonneg hu hv]

/-- The single-residue test when the virtual light probability is at
least one half gives the manuscript’s positive first moment per test. -/
theorem good_residue_single_bounds (u w A : ℝ)
    (hu : 0 ≤ u) (hw : 1/2 ≤ w) (hw' : w ≤ 1) (hA : |A - w*u| ≤ u/4) :
    u/4 ≤ A ∧ A ≤ 5*u/4 := by
  have h₁ := mul_le_mul_of_nonneg_right hw hu
  have h₂ := mul_le_mul_of_nonneg_right hw' hu
  have h₃ := abs_le.mp hA
  constructor <;> nlinarith

/-- Literal weighted second moment expansion for a count of hits. -/
theorem residue_hit_moments {α β : Type*} (W : Finset α) (T : Finset β)
    (ρ : α → ℝ) (a : α → β → ℝ) :
    (∑ x ∈ W, ρ x * (∑ t ∈ T, a x t)) =
      (∑ t ∈ T, ∑ x ∈ W, ρ x * a x t) ∧
    (∑ x ∈ W, ρ x * (∑ t ∈ T, a x t)^2) =
      (∑ i ∈ T, ∑ j ∈ T, ∑ x ∈ W, ρ x * a x i * a x j) := by
  constructor
  · simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  · simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (t := T)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm (t := T)]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))

#print axioms good_residue_pair_bound
#print axioms good_residue_single_bounds
#print axioms residue_hit_moments
end QuantitativePratt
