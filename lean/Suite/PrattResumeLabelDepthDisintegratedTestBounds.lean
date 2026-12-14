import Suite.PrattResumeLabelDepthMarkedDisintegration
import Suite.PrattResumeLabelDepthIntervalFiberBound
import Suite.PrattResumeLabelDepthSmoothLawDistance
namespace Pratt
open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped Classical ENNReal BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_disintegrated_single_test_bound (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure (Icc (0:ℝ) 1×ℝ))
      {z | z.1.val≤t}=ENNReal.ofReal t)
    (μ : ProbabilityMeasure ℝ) (D : ℝ) (F : PrattBoundedSmoothTest)
    (hI : ∀ s t : ℝ,0<s→s<t→t<1→
      |(∫ z in (Ioc s t×ˢ univ),F.f z.2 ∂prattLabelMarkedRealExtension ν)-
        (t-s)*(∫ z,F.f z ∂(μ:Measure ℝ))|≤D*(t-s)) :
    ∀ᵐ v ∂prattUnitUniform,
      |(∫ y,F.f y ∂prattLabelMarkedConditional ν v)-(∫ y,F.f y ∂(μ:Measure ℝ))|≤D := by
  let ρ := prattLabelMarkedConditional ν
  let JL := prattLabelMarkedRealExtension ν
  let J := ∫ y,F.f y ∂(μ:Measure ℝ)
  let g (v : ℝ) := (∫ y,F.f y ∂ρ v)-J
  have hA : Integrable (fun z : ℝ×ℝ=>F.f z.2) JL := by
    obtain ⟨C,hC⟩:=F.bound
    exact (integrable_const C).mono' (F.cont.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun z=>by simpa only [Real.norm_eq_abs] using hC z.2))
  have hJL := pratt_label_marked_real_extension_first ν hCDF
  have hG : Integrable (fun v=>∫ y,F.f y ∂ρ v) prattUnitUniform := by
    rw [←hJL]
    exact hA.integral_condKernel
  change ∀ᵐ v ∂prattUnitUniform,|g v|≤D
  refine pratt_label_interval_uniform_fiber_bound g D (hG.sub (integrable_const J)) ?_
  intro s t hs hst ht
  have hsI : MeasurableSet (Ioc s t) := measurableSet_Ioc
  have hVol : prattUnitUniform.real (Ioc s t)=t-s := by
    unfold prattUnitUniform
    rw [Measure.real_def,Measure.restrict_apply hsI,
      inter_eq_left.mpr (show Ioc s t⊆Ioo 0 1 from fun x hx=>⟨hs.trans hx.1,hx.2.trans_lt ht⟩),
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le)]
  have hCond :
      (∫ v in Ioc s t,∫ y,F.f y ∂ρ v ∂prattUnitUniform)=
        ∫ z in Ioc s t×ˢ univ,F.f z.2 ∂JL := by
    rw [←hJL]
    exact Measure.setIntegral_condKernel_univ_right hsI hA.integrableOn
  unfold g
  rw [integral_sub hG.integrableOn (integrable_const J),setIntegral_const,hVol,smul_eq_mul,hCond]
  exact hI s t hs hst ht

#print axioms pratt_label_disintegrated_single_test_bound
end
end Pratt
