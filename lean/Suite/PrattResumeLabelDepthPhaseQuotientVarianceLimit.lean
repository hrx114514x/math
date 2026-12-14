import Suite.PrattResumeLabelDepthVarianceCoefficientLimit
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1100000

theorem pratt_labels_depth_phase_quotient_variance_limit (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) :
    Tendsto (fun u : ℝ=>
      let Q := prattLabelDepthCenteredPhaseQuotient (Real.log u) (prattLabelDepthPhaseStep u)
      prattLabelPrimeEmpiricalCov Q Q u) atTop
      (𝓝 (((∑' q,c q:ℝ):ℂ)^2*((2-Real.pi^2/6:ℝ):ℂ))) := by
  let F (u : ℝ) := prattLabelPrimeEmpiricalCov
    (prattLabelDepthCenteredPhaseQuotient (Real.log u) (prattLabelDepthPhaseStep u))
    (prattLabelDepthCenteredPhaseQuotient (Real.log u) (prattLabelDepthPhaseStep u)) u
  let M (u : ℝ) :=
      prattLabelDepthAmplitude (prattLabelDepthPhaseStepZ u) (fun _=>1)*
      prattLabelDepthAmplitude (star (prattLabelDepthPhaseStepZ u)) (fun _=>1)*
      (u:ℂ)^(prattLabelDepthPhaseStepZ u+star (prattLabelDepthPhaseStepZ u)-2)*
      ((prattLabelDepthMixedKernel (prattLabelDepthPhaseStepZ u) (star (prattLabelDepthPhaseStepZ u))-1)/
        (prattLabelDepthPhaseStep u:ℂ)^2)
  have hModel := pratt_labels_depth_phase_variance_model_limit H c hTc
  obtain ⟨K,hK,HK⟩ := pratt_labels_depth_phase_quotient_variance_approx H
  have hS := pratt_label_depth_phase_step_punctured.mono_right nhdsWithin_le_nhds
  have hD : Tendsto (fun u=>F u-M u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hT : Tendsto (fun u : ℝ=>K*u^(-(1/5:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/5)).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    filter_upwards [HK,hS.eventually pratt_label_depth_phase_re_near_one,eventually_ge_atTop (1:ℝ)]
      with u HKu hzu hu
    have hu₀ : 0<u := by linarith
    have hh : 0<prattLabelDepthPhaseStep u := by unfold prattLabelDepthPhaseStep; positivity
    have h := HKu (prattLabelDepthPhaseStep u) hh.ne' hzu
    refine h.trans_eq ?_
    unfold prattLabelDepthPhaseStep
    rw [←Real.rpow_natCast (u^(-(1/10:ℝ))) 2,←Real.rpow_mul hu₀.le,mul_div_assoc,←Real.rpow_sub hu₀]
    congr 1
    norm_num
  simpa only [zero_add,sub_add_cancel] using hD.add (show Tendsto M atTop _ from hModel)

#print axioms pratt_labels_depth_phase_quotient_variance_limit
end
end Pratt
