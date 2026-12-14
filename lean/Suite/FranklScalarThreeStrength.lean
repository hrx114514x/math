import Suite.FranklScalarThreeObservation
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklScalarThreeStrength
open Real

theorem terminal_two_linear {d : ℝ} (hd : 1/2 ≤ d) (hd' : d ≤ 1) :
    (if d=1 then log 2*d else min (log 2*d) (-log (1-d)/2)) = log 2*d := by
  by_cases h1 : d = 1
  · simp [h1]
  have hpos : 0 < d := by linarith
  have hu : 0 < 2*d := by positivity
  have hc : 0 < 1-d := sub_pos.mpr (lt_of_le_of_ne hd' h1)
  let w : ℝ := 1/(2*d)
  have hw : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := (div_le_one hu).mpr (by linarith)
  have hws : 0 ≤ 1-w := by linarith
  have he : w*(1-d)+(1-w)*1=1/2 := by
    dsimp [w]
    field_simp
    <;> ring
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-d ∈ Set.Ioi (0:ℝ) from hc) (show (1:ℝ) ∈ Set.Ioi 0 from by norm_num)
    hw hws (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at hh
  rw [he, log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),log_one,zero_sub] at hh
  have hj := mul_le_mul_of_nonneg_left hh hu.le
  have hw' : (2*d)*(w*log (1-d)) = log (1-d) := by dsimp [w]; field_simp
  rw [hw'] at hj
  rw [if_neg h1]
  exact min_eq_left (by nlinarith)

theorem log_three_halves_upper : log (3/2) ≤ 5/12 := by
  have hsmall : (3/2:ℝ)^12 ≤ (8/3:ℝ)^5 := by norm_num
  have hlarge : (8/3:ℝ) ≤ exp 1 := (by norm_num : (8/3:ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le
  have hp := hsmall.trans (pow_le_pow_left₀ (by norm_num) hlarge 5)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at hl
  norm_num at hl
  linarith

/-- The extra linear charges in the strengthened m=3 case of §2 are paid by
the terminal surplus, for the small first coefficients not paid trivially. -/
theorem strengthened_three_small_first {M y z c d : ℝ} (hM : 1 ≤ M)
    (hy : 0 < y) (hz : 0 < z) (hyz : z ≤ y)
    (hc : 0 ≤ c) (hc' : c ≤ 1/10) (hd : 1/2 ≤ d) (hd' : d ≤ 1)
    (htail : max y (z+d*y) ≤ M-c) :
    (log y + log z)/3 + c*log 2 + d*log (3/2) ≤ log M := by
  have h0 : 0 ≤ d := by linarith
  have ht := FranklScalarThreeObservation.three_term_observation hM hy hz hyz hc
    (hc'.trans (by norm_num)) h0 hd' htail
  rw [terminal_two_linear hd hd'] at ht
  have hlog : log (1-c) ≤ -c := by
    have hh := log_le_sub_one_of_pos (by linarith : 0 < 1-c)
    linarith
  have hl2_1 : (2/3:ℝ) ≤ log 2 := (by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans log_two_gt_d9.le
  have hl2_2 : log 2 ≤ 7/10 := log_two_lt_d9.le.trans (by norm_num)
  have hne : c*log 2 + (2/3)*log (1-c) ≤ 1/300 := by
    have h₁ := mul_le_mul_of_nonneg_left hl2_2 hc
    linarith
  have hbo : 1/72 ≤ ((2/3)*log 2 - log (3/2))*d := by
    have h₁ : (1/36:ℝ) ≤ (2/3)*log 2 - log (3/2) := by
      linarith [log_three_halves_upper]
    have h₂ := mul_le_mul_of_nonneg_right h₁ h0
    linarith
  linarith

end FranklScalarThreeStrength

#print axioms FranklScalarThreeStrength.strengthened_three_small_first
