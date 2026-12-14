import Suite.FranklV22YZS7HighMass
namespace FranklV22YZS7Tails
open Real Set FranklV22YZExteriorGram FranklV22YZBreakpoints FranklV22YZClosedRateCell
open FranklV22YZAffineDiagonalTail FranklV22ShiftEntropyConcave FranklV22YZS7HighMass
open FranklV22ShiftRatLog FranklV22YZAdaptiveSecondTier
theorem actual_low_end_f (l c k z : ℝ)
    (hLog : l≤log 20) (hl : 0≤l) (hc : 0≤c) (hk : 0≤k)
    (hW : 1/sqrt (om:ℝ)≤c*sqrt (2*l)+k*l+z)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 0.05) :
    f x≤sqrt (om:ℝ)*(c*g x+k*h x+z*x) := by
  rcases eq_or_lt_of_le hx.1 with E|X
  · rw [←E]; norm_num [f_eq,g,D,h]
  have x1 : x≤1 := hx.2.trans (by norm_num)
  have Xsq : x^2≤0.0025 := by
    have T := pow_le_pow_left₀ X.le hx.2 2
    norm_num at T ⊢
    exact T
  have A : (2*l:ℝ)≤-log 0.0025 := by
    rw [show (0.0025:ℝ)=(20^2)⁻¹ by norm_num,log_inv,log_pow,neg_neg]
    norm_num
    linarith only [hLog]
  have B : l≤-log 0.05 := by
    rw [show (0.05:ℝ)=(20:ℝ)⁻¹ by norm_num,log_inv,neg_neg]
    exact hLog
  have L := h_lower_small (2*l) 0.0025 (x^2) (sq_pos_of_pos X) Xsq (by norm_num) A
  have H := h_lower_small l 0.05 x X hx.2 (by norm_num) B
  have G : x*sqrt (2*l)≤g x := by
    unfold g
    rw [show x*sqrt (2*l)=sqrt (x^2*(2*l)) by rw [sqrt_mul (sq_nonneg x),sqrt_sq X.le]]
    apply sqrt_le_sqrt
    nlinarith only [L]
  have F : f x≤x := by
    rw [f_eq]
    exact (sqrt_le_sqrt (D_le_sq x X x1)).trans_eq (sqrt_sq X.le)
  have O : (0:ℝ)<sqrt (om:ℝ) := sqrt_pos.2 (by norm_num [om])
  have Q : x≤sqrt (om:ℝ)*(c*sqrt (2*l)+k*l+z)*x := by
    have P := mul_le_mul_of_nonneg_right ((div_le_iff₀ O).1 hW) X.le
    linarith only [P,show (c*sqrt (2*l)+k*l+z)*sqrt (om:ℝ)*x =
      sqrt (om:ℝ)*(c*sqrt (2*l)+k*l+z)*x by ring]
  apply F.trans (Q.trans _)
  have M := mul_le_mul_of_nonneg_left G hc
  have N := mul_le_mul_of_nonneg_left H hk
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [M,N]) O.le

theorem actual_far_upper_f (x : ℝ) (hx : x∈Icc (0.9999999:ℝ) 1) :
    f x≤sqrt (om:ℝ)*(0.47*g x) := by
  have La : (15:ℝ)≤log 5000000 := by
    have A := (directed_log 5000000 (by norm_num) (by decide +kernel)).1
    have B : ((15:ℚ):ℝ)≤(lower 5000000:ℝ) := Rat.cast_le.mpr (by decide +kernel : (15:ℚ)≤lower 5000000)
    norm_num at A B ⊢
    exact B.trans A
  have H : 1-x*x≤(1:ℝ)/5000000 := by
    have Q := pow_le_pow_left₀ (show 0≤(0.9999999:ℝ) by norm_num) hx.1 2
    nlinarith only [Q]
  have B : (15:ℝ)≤-log (1/5000000) := by
    rw [one_div,log_inv,neg_neg]
    exact La
  have Q := diag_high_generic x (1/5000000) 15 (by linarith [hx.1]) hx.2 H (by norm_num) (by norm_num) B
  rw [f_eq]
  change _≤sqrt (om:ℝ)*(0.47*sqrt (h (x^2)))
  have R : sqrt (om:ℝ)*(0.47*sqrt (h (x^2))) =
      sqrt (((om:ℝ)*0.47^2)*h (x^2)) := by
    rw [sqrt_mul (by norm_num [om] : 0≤(om:ℝ)*0.47^2),sqrt_mul (by norm_num [om]),sqrt_sq (by norm_num : (0:ℝ)≤0.47)]
    ring
  rw [R]
  apply sqrt_le_sqrt
  rw [←pow_two] at Q
  have K : (7/10:ℝ)/15≤(om:ℝ)*0.47^2 := by norm_num [om]
  exact Q.trans (mul_le_mul_of_nonneg_right K (by
    change 0≤h (x^2)
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact binEntropy_nonneg (sq_nonneg _) (by nlinarith [hx.1,hx.2,mul_nonneg (show (0:ℝ)≤x by linarith [hx.1]) (sub_nonneg.2 hx.2)])))
#print axioms actual_low_end_f
#print axioms actual_far_upper_f
end FranklV22YZS7Tails
