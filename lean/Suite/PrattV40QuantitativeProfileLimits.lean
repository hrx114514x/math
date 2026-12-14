import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

namespace QuantitativePratt
open Filter
open scoped Topology

theorem log_profile_base_le (x : ℝ) (hx : 4 ≤ x) :
    Real.log (1+x^2/Real.log 2) ≤ 3*Real.log x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 ≤ x := by linarith
  have hInv : 1/(Real.log 2) ≤ 2 := (div_le_iff₀ hlog).2 (by linarith [Real.log_two_gt_d9])
  have hdiv := mul_le_mul_of_nonneg_left hInv (sq_nonneg x)
  have hsq : 1 ≤ x^2 := by nlinarith
  have hh := mul_nonneg (show 0 ≤ x-3 by linarith) (sq_nonneg x)
  have hb : 1+x^2/Real.log 2 ≤ x^3 := by
    rw [div_eq_mul_inv]
    rw [one_div] at hdiv
    nlinarith only [hdiv,hh,hsq]
  have hh := Real.log_le_log (by positivity) hb
  rwa [Real.log_pow] at hh

/-- Actual elementary estimate replacing the source's o(v) assertion
for continuation profiles, with v = log n. -/
theorem continuation_profile_log_little (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in atTop, Real.sqrt v * Real.log (1+v^2/Real.log 2) ≤ ε*v := by
  have h := (isLittleO_log_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).bound
    (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ), h] with v hv hv'
  have hlog : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have h0 : 0 ≤ v := by linarith
  have hv'' : Real.log v ≤ (ε/3)*Real.sqrt v := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hlog,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hv'
  have h1 := mul_le_mul_of_nonneg_left (log_profile_base_le v hv) (Real.sqrt_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left hv'' (Real.sqrt_nonneg v)
  rw [← mul_assoc, mul_comm (Real.sqrt v) (ε/3), mul_assoc, Real.mul_self_sqrt h0] at h2
  linarith only [h1,h2]

/-- Actual elementary estimate replacing the source's o(n_i) assertion
for the qualifying prefix profiles in any of its groups. -/
theorem prefix_profile_log_little (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (Real.log x) * Real.log (1+x^2/Real.log 2) ≤ ε*x := by
  have h := (isLittleO_log_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).bound
    (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ),h] with x hx hx'
  have h0 : 0 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsqrt : Real.sqrt (Real.log x) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)])
  have hx'' : Real.log x ≤ (ε/3)*Real.sqrt x := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hlog,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hx'
  have h1 := mul_le_mul_of_nonneg_left (log_profile_base_le x hx) (Real.sqrt_nonneg (Real.log x))
  have h2 := mul_le_mul_of_nonneg_right hsqrt hlog
  have h3 := mul_le_mul_of_nonneg_left hx'' (Real.sqrt_nonneg x)
  rw [← mul_assoc, mul_comm (Real.sqrt x) (ε/3), mul_assoc, Real.mul_self_sqrt h0] at h3
  linarith only [h1,h2,h3]

#print axioms continuation_profile_log_little
#print axioms prefix_profile_log_little
end QuantitativePratt
