import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- The fixed-start corollary's actual exponential tilt of a smooth
block. Cheap paths retain their original weight; expensive paths lose
at least the factor exp(-t*B), on the same finite path space. -/
theorem smooth_block_exponential_tilt {Ω : Type*} (W : Finset Ω)
    (w c : Ω → ℝ) (t B ε : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hw : ∀ x ∈ W, 0 ≤ w x) (hc : ∀ x ∈ W, 0 ≤ c x)
    (hTotal : (∑ x ∈ W, w x) = 1)
    (hCheap : (∑ x ∈ W.filter (fun x => c x ≤ B), w x) ≤ ε) :
    (∑ x ∈ W, w x * Real.exp (-t*c x)) ≤
      1 - (1-ε) * (1-Real.exp (-t*B)) := by
  classical
  let C := W.filter (fun x => c x ≤ B)
  let H := W.filter (fun x => ¬c x ≤ B)
  let q := Real.exp (-t*B)
  have hq : q ≤ 1 := (Real.exp_le_one_iff).2 (by nlinarith)
  have hsplit (y : Ω → ℝ) : (∑ x ∈ C, y x) + (∑ x ∈ H, y x) = ∑ x ∈ W, y x :=
    Finset.sum_filter_add_sum_filter_not W (fun x => c x ≤ B) y
  have hlo : (∑ x ∈ C, w x * Real.exp (-t*c x)) ≤ ∑ x ∈ C, w x := by
    apply Finset.sum_le_sum
    intro x hx
    have h1 := hw x (Finset.mem_filter.mp hx).1
    have h2 := hc x (Finset.mem_filter.mp hx).1
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff).2 (by nlinarith)) h1
  have hhi : (∑ x ∈ H, w x * Real.exp (-t*c x)) ≤ (∑ x ∈ H, w x) * q := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    have h1 := hw x (Finset.mem_filter.mp hx).1
    have h2 := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx).2)
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp).2 (by nlinarith)) h1
  have hA : (∑ x ∈ H, w x) = 1 - ∑ x ∈ C, w x := by linarith [hsplit w]
  rw [← hsplit (fun x => w x * Real.exp (-t*c x))]
  calc
    _ ≤ (∑ x ∈ C, w x) + (∑ x ∈ H, w x)*q := add_le_add hlo hhi
    _ = q + (∑ x ∈ C, w x) * (1-q) := by rw [hA]; ring
    _ ≤ q + ε*(1-q) := add_le_add_left
      (mul_le_mul_of_nonneg_right hCheap (sub_nonneg.mpr hq)) _
    _ = _ := by ring

#print axioms smooth_block_exponential_tilt
end QuantitativePratt
