import Suite.PrattResumeLabelDepthSmoothEnvelope
import Suite.PrattResumeArctanSeparates
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

/-- An honest matching sufficient endgame: if every subsequential law
satisfies the common bounded smooth recursion contraction then all are
the same true law. No optimal conditional coupling is a premise. -/
theorem pratt_smooth_limit_set_identified (L : Set (ProbabilityMeasure ℝ))
    (hL : L.Nonempty) (μ : ProbabilityMeasure ℝ) (K κ : ℝ) (hκ : κ<1)
    (hK : ∀ ν∈L,PrattSmoothLawBound ν μ K)
    (hRecur : ∀ D : ℝ,(∀ ν∈L,PrattSmoothLawBound ν μ D) →
      ∀ ν∈L,PrattSmoothLawBound ν μ (κ*D)) :
    ∀ ν∈L,ν=μ := by
  intro ν hν
  apply ProbabilityMeasure.toMeasure_injective
  exact pratt_bounded_smooth_tests_separate (ν:Measure ℝ) (μ:Measure ℝ)
    (pratt_smooth_envelope_collapse L hL μ K κ hκ hK hRecur ν hν)

theorem pratt_smooth_limit_tendsto {I : Type*} (l : Filter I) [l.IsCountablyGenerated]
    (u : I→ProbabilityMeasure ℝ) (L : Set (ProbabilityMeasure ℝ)) (hL : L.Nonempty)
    (hSub : ∀ s : ℕ→I,Tendsto s atTop l →
      ∃ m : ℕ→ℕ,∃ ν∈L,Tendsto (u∘s∘m) atTop (𝓝 ν))
    (μ : ProbabilityMeasure ℝ) (K κ : ℝ) (hκ : κ<1)
    (hK : ∀ ν∈L,PrattSmoothLawBound ν μ K)
    (hRecur : ∀ D : ℝ,(∀ ν∈L,PrattSmoothLawBound ν μ D) →
      ∀ ν∈L,PrattSmoothLawBound ν μ (κ*D)) :
    Tendsto u l (𝓝 μ) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨m,ν,hν,h⟩:=hSub s hs
  have hN := pratt_smooth_limit_set_identified L hL μ K κ hκ hK hRecur ν hν
  exact ⟨m,hN ▸ h⟩

#print axioms pratt_smooth_limit_tendsto
end
end Pratt
