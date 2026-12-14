import Suite.FranklV10MaskedUniformPriority
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace FranklV10MaskedPriorityIntegral
open MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Genuine continuous probability averaging of the exact masked
positive-part bound. No finite discretization or sample approximation. -/
theorem positive_part_after_priority_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G Δ A B : Ω→ℝ) {H c : ℝ} (hc : 0≤c)
    (hG : Integrable G μ) (hΔ : Integrable Δ μ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hmax : Integrable (fun ω => max (Δ ω-A ω-B ω) 0) μ)
    (hlocal : ∀ᵐ ω ∂μ,G ω+c*max (Δ ω-A ω-B ω) 0≤H) :
    (∫ ω,G ω ∂μ)+c*max ((∫ ω,Δ ω ∂μ)-(∫ ω,A ω ∂μ)-(∫ ω,B ω ∂μ)) 0≤H := by
  let E := fun ω => max (Δ ω-A ω-B ω) 0
  have he : Integrable E μ := hmax
  have hd : Integrable (fun ω => Δ ω-A ω-B ω) μ := (hΔ.sub hA).sub hB
  have hnon : 0≤∫ ω,E ω ∂μ := integral_nonneg (fun ω => le_max_right _ _)
  have h₁ : (∫ ω,Δ ω-A ω-B ω ∂μ)≤∫ ω,E ω ∂μ :=
    integral_mono hd he (fun ω => le_max_left _ _)
  have e₁ : (∫ ω,Δ ω-A ω-B ω ∂μ)=(∫ ω,Δ ω-A ω ∂μ)-(∫ ω,B ω ∂μ) :=
    integral_sub (hΔ.sub hA) hB
  have e₂ : (∫ ω,Δ ω-A ω ∂μ)=(∫ ω,Δ ω ∂μ)-(∫ ω,A ω ∂μ) := integral_sub hΔ hA
  rw [e₁,e₂] at h₁
  have hh := integral_mono_ae (hG.add (he.const_mul c)) (integrable_const H) hlocal
  have e₃ : (∫ ω,G ω+c*E ω ∂μ)=(∫ ω,G ω ∂μ)+(∫ ω,c*E ω ∂μ) := integral_add hG (he.const_mul c)
  change (∫ ω,G ω+c*E ω ∂μ)≤∫ _ : Ω,H ∂μ at hh
  rw [e₃,integral_const_mul,integral_const] at hh
  simp only [measureReal_univ_eq_one,one_smul] at hh
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (max_le h₁ hnon) hc) _).trans hh

end
end FranklV10MaskedPriorityIntegral
#print axioms FranklV10MaskedPriorityIntegral.positive_part_after_priority_integral
