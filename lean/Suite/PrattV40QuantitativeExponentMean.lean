import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Sum of the source's exponent probabilities over exponent j≥1.
The index n is j−1. -/
theorem smooth_prime_exponent_normalized (p : ℝ) (hp : 1 < p) :
    HasSum (fun n : ℕ => (p-1)*(p⁻¹)^(n+1)) 1 := by
  have h0 : 0 < p := by linarith
  have hr0 : 0 ≤ p⁻¹ := by positivity
  have hr1 : p⁻¹ < 1 := by simpa [one_div] using (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hp)
  have hh := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((p-1)*p⁻¹)
  convert hh using 1
  · ext n
    rw [pow_succ]
    ring
  · have hp' : p-1 ≠ 0 := by linarith
    field_simp <;> ring

/-- Actual expected exponent of the independent geometric prime
coordinate, equal to p/(p−1). -/
theorem smooth_prime_exponent_mean (p : ℝ) (hp : 1 < p) :
    HasSum (fun n : ℕ => ((n : ℝ)+1)*(p-1)*(p⁻¹)^(n+1)) (p / (p-1)) := by
  have h0 : 0 < p := by linarith
  have hr0 : 0 ≤ p⁻¹ := by positivity
  have hr1 : p⁻¹ < 1 := by simpa [one_div] using (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hp)
  have hh := ((hasSum_coe_mul_geometric_of_norm_lt_one (r := p⁻¹)
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1)).add
      (hasSum_geometric_of_lt_one hr0 hr1)).mul_left ((p-1)*p⁻¹)
  convert hh using 1
  · ext n
    rw [pow_succ]
    ring
  · have hp' : p-1 ≠ 0 := by linarith
    field_simp <;> ring

/-- For each dividing prime, its expected contribution to log m is at
most twice its contribution to log d. -/
theorem smooth_prime_log_mean_le (p : ℝ) (hp : 2 ≤ p) :
    (∑' n : ℕ, ((n : ℝ)+1)*(p-1)*(p⁻¹)^(n+1)*Real.log p) ≤ 2 * Real.log p := by
  have h1 : 1 < p := by linarith
  rw [((smooth_prime_exponent_mean p h1).mul_right (Real.log p)).tsum_eq]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg h1.le)
  apply (div_le_iff₀ (by linarith : 0 < p-1)).2
  linarith

#print axioms smooth_prime_exponent_normalized
#print axioms smooth_prime_exponent_mean
#print axioms smooth_prime_log_mean_le
end QuantitativePratt
