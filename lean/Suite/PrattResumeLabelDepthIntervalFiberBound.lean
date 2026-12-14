import Suite.PrattResumeLabelUnitUniformQuantileLaw
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Pratt
open Filter MeasureTheory Set Topology Metric
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1900000

/-- Transfer interval-average tests to true almost-everywhere conditional
bounds, using the Lebesgue differentiation theorem on the actual line. -/
theorem pratt_label_interval_uniform_fiber_bound (g : ℝ→ℝ) (D : ℝ)
    (hg : Integrable g prattUnitUniform)
    (hI : ∀ a b : ℝ,0<a→a<b→b<1→
        |∫ x in Ioc a b,g x ∂prattUnitUniform|≤D*(b-a)) :
    ∀ᵐ x ∂prattUnitUniform,|g x|≤D := by
  let F := (Ioo (0:ℝ) 1).indicator g
  have hF : Integrable F volume := (integrable_indicator_iff measurableSet_Ioo).2 hg
  have hL := IsUnifLocDoublingMeasure.ae_tendsto_average volume hF.locallyIntegrable (1:ℝ)
  rw [prattUnitUniform,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hL] with x hx hxI
  rw [show g x=F x from (indicator_of_mem hxI g).symm]
  have hA := hx (fun _ : ℝ=>x) (fun r : ℝ=>r)
    (show Tendsto (fun r : ℝ=>r) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, x∈closedBall x (1*r) from by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_closedBall_self (by simpa only [one_mul] using (show (0:ℝ)<r from hr).le))
  apply le_of_tendsto hA.abs
  have hM : 0<min x (1-x) := lt_min hxI.1 (sub_pos.mpr hxI.2)
  filter_upwards [Ioo_mem_nhdsGT hM] with r hr
  have har : 0<x-r := sub_pos.mpr (hr.2.trans_le (min_le_left _ _))
  have hbr : x+r<1 := by linarith only [hr.2.trans_le (min_le_right x (1-x))]
  have hab : x-r<x+r := by linarith only [hr.1]
  have hS : (Ioc (x-r) (x+r))⊆Ioo (0:ℝ) 1 := fun y hy=>
    ⟨har.trans hy.1,hy.2.trans_lt hbr⟩
  have hEq : (∫ y in Icc (x-r) (x+r),F y ∂volume)=
      ∫ y in Ioc (x-r) (x+r),g y ∂prattUnitUniform := by
    rw [integral_Icc_eq_integral_Ioc]
    unfold F prattUnitUniform
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hS]
    exact setIntegral_congr_fun measurableSet_Ioc (fun y hy=>indicator_of_mem (hS hy) g)
  have hR : (volume : Measure ℝ).real (Icc (x-r) (x+r))=x+r-(x-r) := by
    rw [Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [Real.closedBall_eq_Icc,setAverage_eq,hR,smul_eq_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),hEq]
  rw [←div_eq_inv_mul]
  exact (div_le_iff₀ (sub_pos.mpr hab)).mpr (hI (x-r) (x+r) har hab hbr)

#print axioms pratt_label_interval_uniform_fiber_bound
end
end Pratt
