import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Exact geometric row-tail summation used by the original uniform
exceptionally-long-chain corollary, with integer cut n. -/
theorem exponential_length_tail (κ : ℝ) (n : ℕ) (hκ : 0 < κ) :
    HasSum (fun j : ℕ => Real.exp (-κ * ((n : ℝ) + j)))
      (Real.exp (-κ * n) / (1-Real.exp (-κ))) := by
  have hneg : -κ < 0 := by linarith
  have hr : Real.exp (-κ) < 1 := (Real.exp_lt_one_iff).2 hneg
  have H := (hasSum_geometric_of_lt_one (Real.exp_pos (-κ)).le hr).mul_left (Real.exp (-κ * n))
  convert H using 1
  · ext j
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
 
/-- The source's power saving after combining the unrestricted transfer
exponent budget and the exponential row-tail saving. -/
theorem exponential_length_tail_power_bound (X κ a s : ℝ) (n : ℕ)
    (hX : 1 ≤ X) (hκ : 0 < κ) (_ha : 0 < a)
    (hn : (a/2) * Real.log X ≤ n) (hs : s-1 ≤ κ*a/4) :
    X^s * (∑' j : ℕ, Real.exp (-κ * ((n : ℝ)+j))) ≤
      X^(1-κ*a/4) / (1-Real.exp (-κ)) := by
  rw [(exponential_length_tail κ n hκ).tsum_eq, ← mul_div_assoc]
  have hr : Real.exp (-κ) < 1 := (Real.exp_lt_one_iff).2 (by linarith)
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
  have hX' : 0 < X := (by norm_num : (0 : ℝ) < 1).trans_le hX
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [Real.rpow_def_of_pos hX', Real.rpow_def_of_pos hX', ← Real.exp_add]
  apply (Real.exp_le_exp).2
  have H1 := mul_le_mul_of_nonneg_left hn hκ.le
  have H2 := mul_le_mul_of_nonneg_right hs hL
  nlinarith

#print axioms exponential_length_tail
#print axioms exponential_length_tail_power_bound
end QuantitativePratt
