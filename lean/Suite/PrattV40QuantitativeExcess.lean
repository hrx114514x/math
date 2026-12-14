import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuantitativePratt

open scoped BigOperators

/-- The untruncated log cost and the log cost on large prime factors,
after bounding the total excess between the old and new caps. -/
theorem window_cost_of_excess {ι : Type*} (W : Finset ι)
    (x big : ι → ℝ) (A B E : ℝ)
    (hAB : A ≤ B) (hEA : E < B - A)
    (hbig_le : ∀ i ∈ W, big i ≤ x i)
    (hbig_large : ∀ i ∈ W, 0 < big i → 2 * A ≤ x i)
    (hbudget : ∑ i ∈ W, (min (x i) B - min (x i) A) ≤ E) :
    (∑ i ∈ W, x i) ≤ (W.card : ℝ) * A + E ∧
      (∑ i ∈ W, big i) ≤ 2 * E := by
  classical
  let e : ι → ℝ := fun i => min (x i) B - min (x i) A
  have he (i : ι) : 0 ≤ e i := sub_nonneg.mpr (min_le_min le_rfl hAB)
  have hterm (i : ι) (hi : i ∈ W) : e i ≤ E :=
    (Finset.single_le_sum (f := e) (fun j _ => he j) hi).trans hbudget
  have hlt (i : ι) (hi : i ∈ W) : x i < B := by
    by_contra! h
    have hmin : min (x i) A = A := min_eq_right (hAB.trans h)
    have hh := hterm i hi
    simp only [e, min_eq_right h, hmin] at hh
    linarith
  have hcost (i : ι) (hi : i ∈ W) : x i ≤ A + e i := by
    have hm := min_le_right (x i) A
    simp only [e, min_eq_left (hlt i hi).le]
    linarith
  have hcostbig (i : ι) (hi : i ∈ W) : big i ≤ 2 * e i := by
    by_cases h : 0 < big i
    · have h1 := hbig_large i hi h
      have h2 := hbig_le i hi
      have h3 := hcost i hi
      linarith
    · have h1 := he i
      linarith
  constructor
  · calc
      ∑ i ∈ W, x i ≤ ∑ i ∈ W, (A + e i) :=
        Finset.sum_le_sum hcost
      _ = (W.card : ℝ) * A + ∑ i ∈ W, e i := by simp [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add_left hbudget _
  · calc
      ∑ i ∈ W, big i ≤ ∑ i ∈ W, 2 * e i := Finset.sum_le_sum hcostbig
      _ = 2 * ∑ i ∈ W, e i := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by norm_num)

#print axioms window_cost_of_excess
end QuantitativePratt
