import Suite.FranklV22YZExteriorGram
import Suite.FranklV22ShiftLateScalar
namespace FranklV22YZPlaneIntervals
open Real Set Finset Filter FranklV22YZExteriorGram FranklV22ShiftEntropyConcave
open FranklV22ShiftEntropySeries FranklV22ShiftSeriesEndpoint
open scoped Topology
noncomputable def Fnorm (x : ℝ) := sqrt (D x x)/x
private theorem gram_norm_eq (x : ℝ) (hx : 0<x) :
    h x/x+h x/x-h (x*x)/(x*x) = D x x/(x*x) := by
  unfold D
  field_simp [hx.ne']
  ring
theorem f_norm_identity (x : ℝ) (hx : 0<x) :
    Fnorm x = sqrt (D x x/(x*x)) := by
  unfold Fnorm
  rw [Real.sqrt_div' _ (mul_nonneg hx.le hx.le)]
  rw [← pow_two,Real.sqrt_sq hx.le]
theorem normalized_debit_antitone {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤1) :
    D y y/(y*y) ≤ D x x/(x*x) := by
  have hy0 := hx.trans_le hxy
  have hL := gram_limit hy0 hy hy0 hy
  have hR := gram_limit hx (hxy.trans hy) hx (hxy.trans hy)
  rw [gram_norm_eq y hy0] at hL
  rw [gram_norm_eq x hx] at hR
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards with N
  unfold F
  apply sum_le_sum
  intro k hk
  have pp : x^(k-1) ≤ y^(k-1) := pow_le_pow_left₀ hx.le hxy _
  have py : y^(k-1) ≤ 1 := by simpa using (pow_le_pow_left₀ hy0.le hy (k-1))
  have H : (1-y^(k-1))^2 ≤ (1-x^(k-1))^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr py) (by linarith) _
  simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_left H (coef_nonneg k)
theorem normalized_debit_upper (x : ℝ) (hx : 0<x) (hx1 : x≤1) : D x x/(x*x) ≤ 1 := by
  have hL := gram_limit hx hx1 hx hx1
  rw [gram_norm_eq x hx] at hL
  apply le_of_tendsto_of_tendsto hL series_endpoint
  filter_upwards with N
  unfold F
  apply sum_le_sum
  intro k hk
  have px := pow_nonneg hx.le (k-1)
  have py : x^(k-1) ≤ 1 := by simpa using pow_le_pow_left₀ hx.le hx1 (k-1)
  have HH := pow_le_pow_left₀ (sub_nonneg.mpr py) (show 1-x^(k-1) ≤ 1 by linarith) 2
  have H : (1-x^(k-1))^2 ≤ 1 := by simpa using HH
  simpa only [pow_two,mul_assoc,mul_one] using mul_le_mul_of_nonneg_left H (coef_nonneg k)
theorem f_norm_antitone {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤1) : Fnorm y ≤ Fnorm x := by
  rw [f_norm_identity y (hx.trans_le hxy),f_norm_identity x hx]
  exact sqrt_le_sqrt (normalized_debit_antitone hx hxy hy)
theorem f_norm_le_one (x : ℝ) (hx : 0<x) (hx1 : x≤1) : Fnorm x ≤ 1 := by
  rw [f_norm_identity x hx]
  exact sqrt_le_iff.mpr ⟨by norm_num,by simpa using normalized_debit_upper x hx hx1⟩
theorem h_closed_interval_bounds (l x r : ℝ) (hl : 0≤l) (hlx : l≤x) (hxr : x≤r) (hr : r≤1) :
    min (h l) (h r) ≤ h x ∧ h x ≤
      (if r≤1/2 then h r else if 1/2≤l then h l else log 2) := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hlx,hxr.trans hr⟩
  have hs : x ∈ segment ℝ l r := by
    rw [segment_eq_Icc (hlx.trans hxr)]
    exact ⟨hlx,hxr⟩
  refine ⟨strictConcave_binEntropy.concaveOn.ge_on_segment ⟨hl,hlx.trans (hxr.trans hr)⟩ ⟨hl.trans (hlx.trans hxr),hr⟩ hs,?_⟩
  split_ifs with H K
  · exact binEntropy_strictMonoOn.monotoneOn ⟨hx.1,by linarith⟩ ⟨hl.trans (hlx.trans hxr),by linarith⟩ hxr
  · exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith,hlx.trans hx.2⟩ ⟨by linarith,hx.2⟩ hlx
  · exact binEntropy_le_log_two
theorem f_closed_interval_bounds (l x r : ℝ) (hl : 0≤l) (hlx : l≤x) (hxr : x≤r) (hr : r≤1)
    (hr0 : 0<r) :
    l*Fnorm r ≤ sqrt (D x x) ∧ sqrt (D x x) ≤ r*(if l=0 then 1 else Fnorm l) := by
  by_cases hx0 : x=0
  · have HL : l=0 := by linarith
    simp [hx0,HL,D,h,hr0.le]
  have hx : 0<x := lt_of_le_of_ne (hl.trans hlx) (Ne.symm hx0)
  have H := f_norm_antitone hx hxr hr
  have Hr : 0≤Fnorm r := div_nonneg (sqrt_nonneg _) hr0.le
  have Hx : 0≤Fnorm x := div_nonneg (sqrt_nonneg _) hx.le
  have Hmul : x*Fnorm x=sqrt (D x x) := by unfold Fnorm; rw [mul_comm,div_mul_cancel₀ _ hx.ne']
  constructor
  · rw [← Hmul]
    exact (mul_le_mul_of_nonneg_right hlx Hr).trans (mul_le_mul_of_nonneg_left H hx.le)
  · rw [← Hmul]
    apply (mul_le_mul_of_nonneg_right hxr Hx).trans
    apply mul_le_mul_of_nonneg_left _ hr0.le
    split_ifs with hl0
    · exact f_norm_le_one x hx (hxr.trans hr)
    · exact f_norm_antitone (lt_of_le_of_ne hl (Ne.symm hl0)) hlx (hxr.trans hr)
end FranklV22YZPlaneIntervals
#print axioms FranklV22YZPlaneIntervals.f_norm_antitone
#print axioms FranklV22YZPlaneIntervals.f_norm_le_one
#print axioms FranklV22YZPlaneIntervals.h_closed_interval_bounds
#print axioms FranklV22YZPlaneIntervals.f_closed_interval_bounds
