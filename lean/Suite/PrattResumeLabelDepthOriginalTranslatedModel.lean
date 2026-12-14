import Suite.PrattResumeLabelDepthLiteralRealCut
import Suite.PrattResumeGEMLiteralTranslateUnique

namespace Pratt
open MeasureTheory Filter
open scoped Topology
noncomputable section

def PrattLabelDepthOriginalTranslatedModel (β : ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∃ (μ : Measure ℝ) (hμ : IsProbabilityMeasure μ),
    PrattCenteredLaw μ ∧ (@prattGEMMarkedProduct μ hμ).map prattGEMValue=μ ∧
    (∫ z : ℝ,z^2 ∂μ)=2-Real.pi^2/6 ∧
    (ν : Measure ℝ)=μ.map (fun z=>β+z)

/-- Associates the literal fixed-point Z and the exact source cutoff
to the checked logarithmic prime-limit endpoints. -/
theorem pratt_label_actual_depth_original_translated_model
    (H : PrattLabelsExternalH) (β : ℝ) (ν : ProbabilityMeasure ℝ)
    (iν : Integrable id (ν:Measure ℝ))
    (jν : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (mν : (∫ x,x ∂(ν:Measure ℝ))=β)
    (fν : (prattGEMMarkedProduct (ν:Measure ℝ)).map prattGEMValue=(ν:Measure ℝ))
    (W : Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 ν))
    (V : Tendsto (fun u => prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
      (ν:Measure ℝ)) atTop (𝓝 0)) :
    PrattLabelDepthOriginalTranslatedModel β ν ∧ PrattLabelDepthOriginalRealCutLimit ν := by
  obtain ⟨μ,hμ,cμ,fμ,vμ⟩ := pratt_gem_actual_model_exists
  letI : IsProbabilityMeasure μ := hμ
  exact ⟨⟨μ,hμ,cμ,fμ,vμ,pratt_gem_actual_fixed_is_literal_translate
      (ν:Measure ℝ) μ β iν jν mν fν cμ fμ⟩,
    pratt_label_actual_depth_real_cut_limits_from_log_cut H ν W V⟩

#print axioms pratt_label_actual_depth_original_translated_model
end
end Pratt
