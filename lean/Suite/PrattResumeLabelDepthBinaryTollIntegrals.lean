import Suite.PrattResumeLabelDepthIntegralLogProduct
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Real.Pi.Bounds

namespace Pratt
open Real Set MeasureTheory
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 3200000

def binaryTollLog (t : ℝ) : ℝ := t*Real.log t

@[fun_prop] theorem binaryTollLog_continuous : Continuous binaryTollLog := Real.continuous_mul_log

theorem binary_toll_weighted_log_raw (n : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1,t^(n+1)*Real.log t)= -(1/((n:ℝ)+2)^2) := by
  have H := pratt_label_depth_weighted_log_integral n
  simp only [mul_neg,intervalIntegral.integral_neg] at H
  exact neg_eq_iff_eq_neg.mp H

theorem binary_toll_log_integral :
    (∫ t : ℝ in (0:ℝ)..1,binaryTollLog t)= -(1:ℝ)/4 := by
  convert binary_toll_weighted_log_raw 0 using 1 <;> norm_num [binaryTollLog] <;> ring

theorem binary_toll_second_weighted_log :
    (∫ t : ℝ in (0:ℝ)..1,t^2*Real.log t)= -(1:ℝ)/9 := by
  convert binary_toll_weighted_log_raw 1 using 1 <;> norm_num <;> ring

theorem binary_toll_log_square :
    (∫ t : ℝ in (0:ℝ)..1,(binaryTollLog t)^2)=(2:ℝ)/27 := by
  let F (t : ℝ) := t^3*((Real.log t)^2/3-2*Real.log t/9+2/27)
  have q : F=(fun t : ℝ=>t*(binaryTollLog t)^2/3-2*t^2*binaryTollLog t/9+2*t^3/27) := by
    funext t
    unfold F binaryTollLog
    ring
  have hcont : Continuous F := by
    rw [q]
    fun_prop
  have hint : IntervalIntegrable (fun t : ℝ=>(binaryTollLog t)^2) volume 0 1 :=
    (binaryTollLog_continuous.pow 2).intervalIntegrable 0 1
  have D (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt F ((binaryTollLog t)^2) t := by
    have H := Real.hasDerivAt_log ht.1.ne'
    have hh := ((hasDerivAt_id t).pow 3).mul
      ((((H.pow 2).div_const 3).sub ((H.const_mul 2).div_const 9)).add_const (2/27))
    convert hh using 1 <;> simp [F,id_eq,binaryTollLog] <;>
      field_simp [ht.1.ne'] <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0:ℝ)≤1 by norm_num) hcont.continuousOn D hint
  simpa [F] using he

theorem binary_toll_unweighted_log_product_integrable :
    IntervalIntegrable (fun t : ℝ=>Real.log t*Real.log (1-t)) volume 0 1 := by
  apply Classical.byContradiction
  intro h
  have e := intervalIntegral.integral_undef h
  rw [pratt_label_depth_log_product_value] at e
  have hμ : 0 < (3.15-Real.pi)*(3.15+Real.pi) :=
    mul_pos (sub_pos.mpr Real.pi_lt_d2) (by linarith [Real.pi_pos])
  nlinarith only [e,hμ]

private theorem binary_toll_reflection_integral (f : ℝ→ℝ) :
    (∫ t : ℝ in (0:ℝ)..1,f (1-t))=(∫ t : ℝ in (0:ℝ)..1,f t) := by
  simpa using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1)

/-- One integration by parts with an antisymmetric cubic, using the
already verified unweighted mixed logarithm. -/
theorem binary_toll_weighted_log_product :
    (∫ t : ℝ in (0:ℝ)..1,binaryTollLog t*binaryTollLog (1-t))=
       (37:ℝ)/108-Real.pi^2/36 := by
  let G (t : ℝ) := Real.log t*Real.log (1-t)
  let W (t : ℝ) := t^2/2-t^3/3-t/6
  let H (t : ℝ) := (1-2*t)*binaryTollLog t
  let F (t : ℝ) := W t*G t
  let J (t : ℝ) := binaryTollLog t*binaryTollLog (1-t)
  let D (t : ℝ) := (J t-(1/6)*G t)+(1/6)*(H t+H (1-t))
  have cH : Continuous H := by
    unfold H
    exact (continuous_const.sub (continuous_const.mul continuous_id)).mul binaryTollLog_continuous
  have cJ : Continuous J :=
    binaryTollLog_continuous.mul (binaryTollLog_continuous.comp (continuous_const.sub continuous_id))
  have cF : Continuous F := by
    have hh : F=(fun t=>-(1-2*t)/6*J t) := by
      funext t
      unfold F W G J binaryTollLog
      ring
    rw [hh]
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).neg).div_const _).mul cJ
  have dF (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hn : 1-t≠0 := (sub_pos.mpr ht.2).ne'
    have lg := Real.hasDerivAt_log ht.1.ne'
    have lg' : HasDerivAt (fun u : ℝ=>Real.log (1-u)) (-(1-t)⁻¹) t := by
      have f := (Real.hasDerivAt_log hn).comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
      simpa [Function.comp_def] using f
    have wg : HasDerivAt W (t*(1-t)-1/6) t := by
      have u := ((((hasDerivAt_id t).pow 2).div_const 2).sub
        (((hasDerivAt_id t).pow 3).div_const 3)).sub ((hasDerivAt_id t).div_const 6)
      convert u using 1 <;> simp [W] <;> ring
    have F' := wg.mul (lg.mul lg')
    convert F' using 1 <;> unfold D J G W H binaryTollLog <;>
      field_simp [ht.1.ne',hn] <;> ring
  have hJ : IntervalIntegrable J volume 0 1 := cJ.intervalIntegrable _ _
  have hG : IntervalIntegrable G volume 0 1 := binary_toll_unweighted_log_product_integrable
  have hH : IntervalIntegrable H volume 0 1 := cH.intervalIntegrable _ _
  have hHr : IntervalIntegrable (fun t=>H (1-t)) volume 0 1 :=
    (cH.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hGI := hG.const_mul (1/6:ℝ)
  have hJm := hJ.sub hGI
  have hHadd := (hH.add hHr).const_mul (1/6:ℝ)
  have hDI : IntervalIntegrable D volume 0 1 := hJm.add hHadd
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0:ℝ)≤1 by norm_num) cF.continuousOn dF hDI
  have Hvalue : (∫ t : ℝ in (0:ℝ)..1,H t)= -(1:ℝ)/36 := by
    have hh : H=(fun t=>binaryTollLog t-2*(t^2*Real.log t)) := by
      funext t
      unfold H binaryTollLog
      ring
    rw [hh,intervalIntegral.integral_sub (binaryTollLog_continuous.intervalIntegrable _ _)
      ((binaryTollLog_continuous.mul continuous_id).intervalIntegrable 0 1 |>.const_mul (2:ℝ) |> fun h=>by
        convert h using 1
        ext t
        simp only [binaryTollLog,id_eq]
        ring),
      binary_toll_log_integral,intervalIntegral.integral_const_mul,binary_toll_second_weighted_log]
    norm_num
  have Href := binary_toll_reflection_integral H
  have hgv : (∫ t : ℝ in (0:ℝ)..1,G t)=2-Real.pi^2/6 := pratt_label_depth_log_product_value
  have fb : F 1-F 0=0 := by norm_num [F,W,G]
  change (∫ t : ℝ in (0:ℝ)..1,D t)=F 1-F 0 at hv
  rw [fb] at hv
  unfold D at hv
  rw [intervalIntegral.integral_add hJm hHadd,intervalIntegral.integral_sub hJ hGI,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hH hHr,Href,Hvalue,hgv] at hv
  change (∫ t : ℝ in (0:ℝ)..1,J t)=_
  linarith only [hv]

end
end Pratt

#print axioms Pratt.binary_toll_weighted_log_product
#print axioms Pratt.binary_toll_log_square

