import Suite.PrattResumeLabelDepthNearSecondMoment
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1100000

theorem pratt_label_depth_power_quotient_bound (x : ℝ) (hx : 0<x) (hx' : x<1)
    (a : ℂ) (ha : ‖a‖≤1/4) (ha₀ : a≠0) :
    ‖((x:ℂ)^a-1)/a‖≤16*x^(-(3/8:ℝ)) := by
  let w := a*(Real.log x:ℂ)
  have hL : Real.log x≤0 := Real.log_nonpos hx.le hx'.le
  have hWa : ‖w‖=‖a‖*|Real.log x| := by unfold w; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hWa' : w.re≤-(Real.log x)/4 := by
    unfold w
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have hr : -(1/4:ℝ)≤a.re := by
      have := (Complex.abs_re_le_norm a).trans ha
      exact (abs_le.mp this).1
    nlinarith only [mul_le_mul_of_nonpos_right hr hL]
  have hE : ‖Complex.exp w‖≤x^(-(1/4:ℝ)) := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos hx]
    exact Real.exp_le_exp.mpr (by linarith)
  have hP : 1≤x^(-(1/4:ℝ)) := by
    rw [Real.rpow_def_of_pos hx]
    convert Real.exp_le_exp.mpr (show (0:ℝ)≤Real.log x*(-(1/4:ℝ)) by nlinarith) using 1
    simp
  have hB : ‖Complex.exp w-1‖≤(2*x^(-(1/4:ℝ)))*‖w‖ := by
    by_cases hw : ‖w‖≤1
    · have h := Complex.norm_exp_sub_one_sub_id_le hw
      have he := norm_sub_le_norm_sub_add_norm_sub (Complex.exp w-1) w 0
      simp only [sub_zero] at he
      refine he.trans ((add_le_add_right h _).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hw (norm_nonneg w),
        mul_le_mul_of_nonneg_right hP (norm_nonneg w)]
    · have H := norm_sub_le (Complex.exp w) (1:ℂ)
      rw [norm_one] at H
      refine H.trans ((add_le_add_right hE _).trans ?_)
      have hw' : 1≤‖w‖ := (lt_of_not_ge hw).le
      nlinarith only [hP,mul_le_mul_of_nonneg_left hw' (show 0≤x^(-(1/4:ℝ)) by positivity)]
  have hLog : |Real.log x|≤8*x^(-(1/8:ℝ)) := by
    rw [abs_of_nonpos hL,Real.rpow_def_of_pos hx]
    have H := Real.add_one_le_exp (Real.log x*(-(1/8:ℝ)))
    linarith
  rw [norm_div,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ←Complex.ofReal_log hx.le,mul_comm (Real.log x:ℂ) a]
  apply (div_le_iff₀ (norm_pos_iff.mpr ha₀)).mpr
  have hR := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (show 0≤2*x^(-(1/4:ℝ)) by positivity)) (norm_nonneg a)
  have he : x^(-(1/4:ℝ))*x^(-(1/8:ℝ))=x^(-(3/8:ℝ)) := by
    rw [←Real.rpow_add hx]
    congr 1
    norm_num
  calc
    ‖Complex.exp w-1‖ ≤ (2*x^(-(1/4:ℝ)))*‖w‖ := hB
    _ = (2*x^(-(1/4:ℝ)) * |Real.log x|)*‖a‖ := by rw [hWa]; ring
    _ ≤ (2*x^(-(1/4:ℝ)) * (8*x^(-(1/8:ℝ))))*‖a‖ := hR
    _ = _ := by rw [show 2*x^(-(1/4:ℝ))*(8*x^(-(1/8:ℝ))) =
      16*(x^(-(1/4:ℝ))*x^(-(1/8:ℝ))) by ring,he]

theorem pratt_label_depth_power_quotient_limit (x : ℝ) (hx : 0<x) :
    Tendsto (fun a : ℂ=>((x:ℂ)^a-1)/a) (𝓝[≠] (0:ℂ)) (𝓝 (Real.log x:ℂ)) := by
  have h := (((hasDerivAt_id (0:ℂ)).mul_const (Real.log x:ℂ)).cexp)
  have H : HasDerivAt (fun a : ℂ=>Complex.exp (a*(Real.log x:ℂ))) (Real.log x:ℂ) 0 := by
    simpa only [id_eq,one_mul,zero_mul,Complex.exp_zero,mul_one] using h
  convert hasDerivAt_iff_tendsto_slope.mp H using 1
  funext a
  rw [slope_def_field,sub_zero,zero_mul,Complex.exp_zero,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),←Complex.ofReal_log hx.le,
    mul_comm (Real.log x:ℂ)]

#print axioms pratt_label_depth_power_quotient_bound
#print axioms pratt_label_depth_power_quotient_limit
end
end Pratt
