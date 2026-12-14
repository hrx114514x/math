import Suite.PrattResumeLabelTransportRootPartial

namespace Pratt
open MeasureTheory Set
open scoped Interval
noncomputable section

def prattLabelTransportProfileModel (s A v : ℝ) : ℝ :=
  A*(1/v-Real.exp s*Real.exp (-v)/s)

theorem pratt_label_transport_model_integral (s V A : ℝ) (hs : 0<s) (hV : s≤V) :
    prattLabelTransportProfileModel s A V/V +
      (∫ t in s..V,prattLabelTransportProfileModel s A t*(1/t+1/t^2)) =
      A*((1/s-1/V)-(1/(2*s^2)-1/(2*V^2))) := by
  let k (t : ℝ) := 1/t+1/t^2
  have hpos (t : ℝ) (ht : t∈uIcc s V) : 0<t := hs.trans_le ((uIcc_of_le hV ▸ ht).1)
  have hC : ContinuousOn k (uIcc s V) :=
    (continuousOn_const.div continuousOn_id (fun t ht=>(hpos t ht).ne')).add
      (continuousOn_const.div (continuousOn_id.pow _) (fun t ht=>pow_ne_zero _ (hpos t ht).ne'))
  have hF : ContinuousOn (fun t : ℝ=>(1/t)*k t) (uIcc s V) :=
    (continuousOn_const.div continuousOn_id (fun t ht=>(hpos t ht).ne')).mul hC
  have hG : ContinuousOn (fun t : ℝ=>Real.exp (-t)*k t) (uIcc s V) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hC
  have hIF : (∫ t in s..V,(1/t)*k t)=(1/s-1/V)+(1/(2*s^2)-1/(2*V^2)) := by
    have HD (t : ℝ) (ht : t∈uIcc s V) :
        HasDerivAt (fun x : ℝ=>-(1/x+1/(2*x^2))) ((1/t)*k t) t := by
      have hn := (hpos t ht).ne'
      have H₁ := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) hn
      have H₂ := (hasDerivAt_const t (1:ℝ)).div (((hasDerivAt_id t).pow 2).const_mul 2)
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
      convert (H₁.add H₂).neg using 1
      simp only [k, id_eq]
      field_simp [hn]
      <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD hF.intervalIntegrable]
    ring
  have hIG : (∫ t in s..V,Real.exp (-t)*k t)=Real.exp (-s)/s-Real.exp (-V)/V :=
    pratt_label_transport_kernel_integral s V hs hV
  have hPoint (x : ℝ) : prattLabelTransportProfileModel s A x*k x =
      A*((1/x)*k x)-(A*Real.exp s/s)*(Real.exp (-x)*k x) := by
    unfold prattLabelTransportProfileModel
    ring
  change prattLabelTransportProfileModel s A V/V +
    (∫ t in s..V,prattLabelTransportProfileModel s A t*k t)=_
  simp_rw [hPoint]
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable.const_mul A)
    (hG.intervalIntegrable.const_mul (A*Real.exp s/s)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hIF,hIG]
  have hS : Real.exp s*Real.exp (-s)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hv₀ := hs.trans_le hV
  unfold prattLabelTransportProfileModel
  calc
    _ = A*((1/s-1/V)+(1/(2*s^2)-1/(2*V^2)))+A/V^2-
        A*(Real.exp s*Real.exp (-s))/s^2 := by ring
    _ = _ := by rw [hS]; ring

#print axioms pratt_label_transport_model_integral
end
end Pratt
