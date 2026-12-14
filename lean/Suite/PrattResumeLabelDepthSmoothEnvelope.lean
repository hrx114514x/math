import Suite.PrattResumeLabelDepthSmoothLawDistance
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def prattSmoothEnvelopeSet (L : Set (ProbabilityMeasure ℝ)) (μ : ProbabilityMeasure ℝ) : Set ℝ :=
  {r | ∃ ν∈L,∃ F : PrattBoundedSmoothTest,
    r=|(∫ x,F.f x ∂(ν:Measure ℝ))-(∫ x,F.f x ∂(μ:Measure ℝ))|}

def prattSmoothEnvelope (L : Set (ProbabilityMeasure ℝ)) (μ : ProbabilityMeasure ℝ) : ℝ :=
  sSup (prattSmoothEnvelopeSet L μ)

def prattZeroSmoothTest : PrattBoundedSmoothTest :=
  ⟨fun _=>0,fun _=>0,(fun x=>hasDerivAt_const x 0),⟨0,by simp⟩,fun x y=>by simp⟩

theorem pratt_smooth_envelope_nonempty (L : Set (ProbabilityMeasure ℝ)) (hL : L.Nonempty)
    (μ : ProbabilityMeasure ℝ) : (prattSmoothEnvelopeSet L μ).Nonempty := by
  obtain ⟨ν,hν⟩:=hL
  exact ⟨_,ν,hν,prattZeroSmoothTest,rfl⟩

theorem pratt_smooth_envelope_bdd (L : Set (ProbabilityMeasure ℝ)) (μ : ProbabilityMeasure ℝ)
    (K : ℝ) (hK : ∀ ν∈L,PrattSmoothLawBound ν μ K) :
    BddAbove (prattSmoothEnvelopeSet L μ) := by
  refine ⟨K,?_⟩
  rintro r ⟨ν,hν,F,rfl⟩
  exact hK ν hν F

theorem pratt_smooth_envelope_upper (L : Set (ProbabilityMeasure ℝ)) (μ : ProbabilityMeasure ℝ)
    (h : BddAbove (prattSmoothEnvelopeSet L μ)) (ν : ProbabilityMeasure ℝ) (hν : ν∈L) :
    PrattSmoothLawBound ν μ (prattSmoothEnvelope L μ) := by
  intro F
  exact le_csSup h ⟨ν,hν,F,rfl⟩

theorem pratt_smooth_envelope_collapse (L : Set (ProbabilityMeasure ℝ)) (hL : L.Nonempty)
    (μ : ProbabilityMeasure ℝ) (K κ : ℝ) (hκ : κ<1)
    (hK : ∀ ν∈L,PrattSmoothLawBound ν μ K)
    (hRecur : ∀ D : ℝ,(∀ ν∈L,PrattSmoothLawBound ν μ D) →
      ∀ ν∈L,PrattSmoothLawBound ν μ (κ*D)) :
    ∀ ν∈L,∀ F : PrattBoundedSmoothTest,
      (∫ x,F.f x ∂(ν:Measure ℝ))=(∫ x,F.f x ∂(μ:Measure ℝ)) := by
  let D := prattSmoothEnvelope L μ
  have hB := pratt_smooth_envelope_bdd L μ K hK
  have hD (ν) (hν : ν∈L) : PrattSmoothLawBound ν μ D :=
    pratt_smooth_envelope_upper L μ hB ν hν
  have hn := pratt_smooth_envelope_nonempty L hL μ
  have hC : D≤κ*D := by
    apply csSup_le hn
    rintro r ⟨ν,hν,F,rfl⟩
    exact hRecur D hD ν hν F
  have hD0 : 0≤D := by
    by_contra! h
    have hκD : D<κ*D := by nlinarith only [mul_pos (sub_pos.mpr hκ) (neg_pos.mpr h)]
    obtain ⟨ν,hν⟩:=hL
    have H := hD ν hν prattZeroSmoothTest
    simp [prattZeroSmoothTest] at H
    exact not_le_of_gt h H
  have hD₁ : D≤0 := by
    by_contra! h
    nlinarith only [hC,mul_pos (sub_pos.mpr hκ) h]
  intro ν hν F
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hD ν hν F).trans hD₁) (abs_nonneg _)))

#print axioms pratt_smooth_envelope_collapse
end
end Pratt
