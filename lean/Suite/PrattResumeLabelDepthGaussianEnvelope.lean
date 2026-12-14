import Suite.PrattResumeLabelDepthGaussianLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_depth_cos_gaussian {t T : ℝ} (ht : |t|≤Real.pi) (hT : 0≤T) :
    Real.exp (-T*(1-Real.cos t))≤Real.exp (-T*(2/Real.pi^2)*t^2) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq ht) hT
  linarith only [h]

theorem pratt_label_depth_gaussian_envelope (W k L ε M : ℝ)
    (hW : 0≤W) (hk : 0<k) (hL : 0≤L) (hε : 0<ε) (hM : 0≤M)
    (f r : ℝ→ℝ) (Y : ℝ→ℝ→ℝ)
    (hf : Tendsto f (𝓝 0) (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hF : ∀ t∈Icc (-W) W,0≤f t ∧ f t≤L)
    (hFI : ∀ u>0,IntervalIntegrable (fun t=>f t*Real.exp (-u*k*t^2)) volume (-W) W)
    (hI : ∀ u>0,IntervalIntegrable (Y u) volume (-W) W)
    (hY : ∀ᶠ u : ℝ in atTop,∀ t∈Icc (-W) W,
       0≤Y u t ∧ Y u t≤(f t+|r u|)*Real.exp (-u*k*t^2)+M*Real.exp (-ε*u)) :
    Tendsto (fun u=>Real.sqrt u*(∫ t in -W..W,Y u t)) atTop (𝓝 0) := by
  have hG := pratt_label_depth_gaussian_window_tendsto W k L hW hk hL f hf hF hFI
  have hD : Tendsto (fun u : ℝ=>Real.sqrt u*Real.exp (-ε*u)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) ε hε
  have hR : Tendsto (fun u : ℝ=>|r u| *Real.sqrt (Real.pi/k)) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,norm_zero,zero_mul] using hr.norm.mul_const (Real.sqrt (Real.pi/k))
  have hBound := (hG.add hR).add (hD.const_mul (2*W*M))
  simp only [zero_add,mul_zero] at hBound
  apply squeeze_zero' ?_ ?_ hBound
  · filter_upwards [hY] with u h
    exact mul_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg (by linarith)
      (fun t ht=>(h t ht).1))
  · filter_upwards [hY,eventually_gt_atTop (0:ℝ)] with u h hu
    let a := u*k
    let g (t : ℝ) := Real.exp (-a*t^2)
    let m := M*Real.exp (-ε*u)
    have ha : 0<a := mul_pos hu hk
    have hWW : -W≤W := by linarith
    have hGI : Integrable g := integrable_exp_neg_mul_sq ha
    have hGII : IntervalIntegrable g volume (-W) W := hGI.intervalIntegrable
    have hInt : IntervalIntegrable (fun t=>f t*g t) volume (-W) W := by simpa only [g,a,neg_mul] using hFI u hu
    have hConst : IntervalIntegrable (fun _ : ℝ=>m) volume (-W) W := intervalIntegrable_const
    have hY' : ∀ t∈Icc (-W) W, Y u t≤(f t*g t+|r u| *g t)+m := by
      intro t ht
      have hQ := (h t ht).2
      unfold m g a
      rw [←add_mul]
      simpa only [neg_mul] using hQ
    have hCmp := intervalIntegral.integral_mono_on hWW (hI u hu)
      ((hInt.add (hGII.const_mul |r u|)).add hConst) hY'
    rw [intervalIntegral.integral_add (hInt.add (hGII.const_mul |r u|)) hConst,
      intervalIntegral.integral_add hInt (hGII.const_mul |r u|),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,show W - -W=2*W by ring] at hCmp
    have hFull : (∫ t in -W..W,g t)≤Real.sqrt (Real.pi/a) := by
      rw [intervalIntegral.integral_of_le hWW,←integral_gaussian a]
      exact setIntegral_le_integral hGI (Eventually.of_forall (fun _=>(Real.exp_pos _).le))
    have hRoot : Real.sqrt u*Real.sqrt (Real.pi/a)=Real.sqrt (Real.pi/k) := by
      rw [←Real.sqrt_mul hu.le]
      congr 1
      unfold a
      field_simp [hu.ne',hk.ne']
      ring
    have hStep := mul_le_mul_of_nonneg_left (hCmp.trans
      (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hFull (abs_nonneg _)) _) _))
      (Real.sqrt_nonneg u)
    have he : Real.sqrt u*((∫ t in -W..W,f t*g t)+|r u| *Real.sqrt (Real.pi/a)+2*W*m)=
      Real.sqrt u*(∫ t in -W..W,f t*g t)+|r u| *Real.sqrt (Real.pi/k)+(2*W*M)*(Real.sqrt u*Real.exp (-ε*u)) := by
      rw [mul_add,mul_add,show Real.sqrt u*(|r u| *Real.sqrt (Real.pi/a))=
        |r u| *(Real.sqrt u*Real.sqrt (Real.pi/a)) by ring,hRoot]
      unfold m
      ring
    rw [he] at hStep
    simpa only [g,a,neg_mul] using hStep

#print axioms pratt_label_depth_cos_gaussian
#print axioms pratt_label_depth_gaussian_envelope
end
end Pratt
