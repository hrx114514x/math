import Suite.PrattResumeSmoothTestNorm
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000

def PrattSmoothLawBound (μ ν : ProbabilityMeasure ℝ) (D : ℝ) : Prop :=
  ∀ F : PrattBoundedSmoothTest,
    |(∫ x,F.f x ∂(μ:Measure ℝ))-(∫ x,F.f x ∂(ν:Measure ℝ))|≤D

def prattSmoothBundled (F : PrattBoundedSmoothTest) : ℝ→ᵇℝ := by
  let C := Classical.choose F.bound
  have hfC := Classical.choose_spec F.bound
  exact BoundedContinuousFunction.mkOfBound ⟨F.f,F.cont⟩ (2*C) (fun x y=>by
    rw [Real.dist_eq]
    change |F.f x-F.f y|≤2*C
    exact (abs_sub _ _).trans (add_le_add (hfC x) (hfC y) |>.trans_eq (by unfold C; ring)))

theorem pratt_smooth_bundled_apply (F : PrattBoundedSmoothTest) (x : ℝ) :
    prattSmoothBundled F x=F.f x := by
  rfl

theorem pratt_smooth_test_integrable (μ : ProbabilityMeasure ℝ)
    (F : PrattBoundedSmoothTest) : Integrable F.f (μ:Measure ℝ) := by
  obtain ⟨C,hfC⟩:=F.bound
  refine (integrable_const C).mono' F.cont.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hfC x)

theorem pratt_smooth_law_bound_weak_closure {ι : Type*} {l : Filter ι} [NeBot l]
    (μ : ι→ProbabilityMeasure ℝ) (ν L : ProbabilityMeasure ℝ)
    (D : ℝ) (hμ : Tendsto μ l (𝓝 L)) (hD : ∀ᶠ n in l,PrattSmoothLawBound (μ n) ν D) :
    PrattSmoothLawBound L ν D := by
  intro F
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (prattSmoothBundled F)
  simp only [pratt_smooth_bundled_apply] at h
  exact le_of_tendsto ((h.sub tendsto_const_nhds).abs) (hD.mono (fun n hn=>hn F))

theorem pratt_smooth_law_affine_bound (μ ν : ProbabilityMeasure ℝ) (D : ℝ)
    (hD : PrattSmoothLawBound μ ν D) (F : PrattBoundedSmoothTest)
    (s w : ℝ) (hw : 0≤w) :
    |(∫ x,F.f (s+w*x) ∂(μ:Measure ℝ))-(∫ x,F.f (s+w*x) ∂(ν:Measure ℝ))|≤w^2*D := by
  rcases eq_or_lt_of_le hw with rfl|hw
  · simp
  have H := hD (F.affine s w hw)
  change |(∫ x,F.f (s+w*x)/(w*w) ∂(μ:Measure ℝ))-
      (∫ x,F.f (s+w*x)/(w*w) ∂(ν:Measure ℝ))|≤D at H
  simp only [integral_div,←sub_div,abs_div,abs_of_pos (mul_pos hw hw)] at H
  exact ((div_le_iff₀ (mul_pos hw hw)).mp H).trans_eq (by ring)

theorem pratt_smooth_law_bound_by_centered_second_moments (μ ν : ProbabilityMeasure ℝ)
    (hμ₁ : Integrable (fun x : ℝ=>x) (μ:Measure ℝ))
    (hν₁ : Integrable (fun x : ℝ=>x) (ν:Measure ℝ))
    (hμ₂ : Integrable (fun x : ℝ=>x^2) (μ:Measure ℝ))
    (hν₂ : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (hm : (∫ x : ℝ,x ∂(μ:Measure ℝ))=(∫ x : ℝ,x ∂(ν:Measure ℝ))) :
    PrattSmoothLawBound μ ν ((∫ x : ℝ,x^2 ∂(μ:Measure ℝ))+(∫ x : ℝ,x^2 ∂(ν:Measure ℝ))) := by
  intro F
  let e (x : ℝ) := F.f x-F.f 0-F.d 0*x
  have hI (γ : ProbabilityMeasure ℝ) (hγ : Integrable (fun x : ℝ=>x) (γ:Measure ℝ)) :
      Integrable e (γ:Measure ℝ) :=
    ((pratt_smooth_test_integrable γ F).sub (integrable_const _)).sub (hγ.const_mul _)
  have hLin (γ : ProbabilityMeasure ℝ) (hγ : Integrable (fun x : ℝ=>x) (γ:Measure ℝ)) :
      (∫ x,e x ∂(γ:Measure ℝ))=
        (∫ x,F.f x ∂(γ:Measure ℝ))-F.f 0-F.d 0*(∫ x : ℝ,x ∂(γ:Measure ℝ)) := by
    unfold e
    have hA : (∫ x,F.f x-F.f 0-F.d 0*x ∂(γ:Measure ℝ))=
        (∫ x,F.f x-F.f 0 ∂(γ:Measure ℝ))-(∫ x,F.d 0*x ∂(γ:Measure ℝ)) :=
      integral_sub ((pratt_smooth_test_integrable γ F).sub (integrable_const _)) (hγ.const_mul _)
    have hB : (∫ x,F.f x-F.f 0 ∂(γ:Measure ℝ))=
        (∫ x,F.f x ∂(γ:Measure ℝ))-(∫ _ : ℝ,F.f 0 ∂(γ:Measure ℝ)) :=
      integral_sub (pratt_smooth_test_integrable γ F) (integrable_const _)
    rw [hA,hB,integral_const_mul,integral_const]
    simp [Measure.real]
  have hB (γ : ProbabilityMeasure ℝ) (hγ₁ : Integrable (fun x : ℝ=>x) (γ:Measure ℝ))
      (hγ₂ : Integrable (fun x : ℝ=>x^2) (γ:Measure ℝ)) :
      |(∫ x,e x ∂(γ:Measure ℝ))|≤∫ x : ℝ,x^2 ∂(γ:Measure ℝ) := by
    rw [←Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono (hI γ hγ₁).norm hγ₂ (fun x=>by
      rw [Real.norm_eq_abs]
      exact F.taylor_bound x))
  have hEq : (∫ x,F.f x ∂(μ:Measure ℝ))-(∫ x,F.f x ∂(ν:Measure ℝ))=
      (∫ x,e x ∂(μ:Measure ℝ))-(∫ x,e x ∂(ν:Measure ℝ)) := by
    rw [hLin μ hμ₁,hLin ν hν₁,hm]
    ring
  rw [hEq]
  exact (abs_sub _ _).trans (add_le_add (hB μ hμ₁ hμ₂) (hB ν hν₁ hν₂))

#print axioms pratt_smooth_law_bound_weak_closure
#print axioms pratt_smooth_law_affine_bound
#print axioms pratt_smooth_law_bound_by_centered_second_moments
end
end Pratt
