import Suite.PrattResumeLabelDepthOriginalTranslatedModel
import Suite.PrattResumeLabelDepthActualMainDistribution

namespace Pratt
open MeasureTheory Filter
noncomputable section

/-- Original labels draft §8 fluctuation theorem, in its literal
cutoff variable and for the actual average tree vertex depth. -/
theorem original_pratt_mean_depth_fluctuation (H : PrattLabelsExternalH) :
    ∃ (β₀ : ℝ) (ν : ProbabilityMeasure ℝ),
      PrattLabelDepthOriginalTranslatedModel β₀ ν ∧ PrattLabelDepthOriginalRealCutLimit ν := by
  obtain ⟨β,ν,iν,M,jν,_V,F,W,Q⟩ := pratt_labels_actual_mean_depth_original_limit_from_H H
  exact ⟨β,ν,pratt_label_actual_depth_original_translated_model H β ν iν jν M F W Q⟩

#print axioms original_pratt_mean_depth_fluctuation
end
end Pratt
