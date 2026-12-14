import Suite.PrattResumeLabelDepthActualFiberInterval
import Suite.PrattResumeLabelDepthAffineFiberUniform
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- On any true marked prime-factor limit, for one bounded smooth test
and all affine updates at once, almost every mark kernel has the same
smooth discrepancy bound as the actual root subsequential laws. -/
theorem pratt_label_actual_conditional_mark_test
    (H : PrattLabelsExternalH) (B : ℕ→ℝ) (K : ℝ) (hK : 0≤K)
    (hQ : ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K)
    (u : ℕ→ℝ) (hu : Tendsto u atTop atTop) (ν : ProbabilityMeasure PrattMarkedSpace)
    (hν : Tendsto (prattLabelNormalizedMarkedLaw B∘u) atTop (𝓝 ν))
    (M : ProbabilityMeasure ℝ) (D : ℝ) (hD : 0≤D)
    (hL : ∀ η∈PrattRootMarkLimitSet B,PrattSmoothLawBound η M D)
    (F : PrattBoundedSmoothTest) :
    ∀ᵐ v ∂prattUnitUniform,∀ s w : ℝ,0≤w→
      |(∫ y,F.f (s+w*y) ∂prattLabelMarkedConditional ν v)-
        (∫ y,F.f (s+w*y) ∂(M:Measure ℝ))|≤w^2*D := by
  apply pratt_label_affine_fiber_uniform ν
    (fun t ht ht'=>pratt_label_marked_limit_first_marginal_cdf B u hu ν hν t ht ht') M D F
  intro G s t hs hst ht
  exact pratt_label_actual_marked_interval_test_limit H B K hK hQ u hu ν hν
    M D hD hL G s t hs hst ht

#print axioms pratt_label_actual_conditional_mark_test
end
end Pratt
