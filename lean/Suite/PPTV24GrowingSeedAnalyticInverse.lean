import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Complex.CauchyIntegral
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section

theorem seed_complex_local_inverse_smooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (f : E→E) (a : E) (D : E→L[ℂ]E)
    (df : HasStrictFDerivAt f D a) (di : Function.Injective D)
    (cf : AnalyticAt ℂ f a) :
    ∃ e : E≃L[ℂ]E, (e:E→L[ℂ]E)=D ∧ ∃ g : E→E,
      AnalyticAt ℂ g (f a) ∧ HasStrictFDerivAt g (e.symm:E→L[ℂ]E) (f a) ∧
      g (f a)=a ∧ ∀ᶠ y in 𝓝 (f a),f (g y)=y := by
  have inj : Function.Injective (D : E→ₗ[ℂ]E) := di
  have surj : Function.Surjective (D : E→ₗ[ℂ]E) := LinearMap.injective_iff_surjective.mp inj
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have he : (e:E→L[ℂ]E)=D := by ext x; rfl
  have hf : HasStrictFDerivAt f (e:E→L[ℂ]E) a := he ▸ df
  let pp := hf.toPartialHomeomorph f
  let g := hf.localInverse f e a
  have gc : AnalyticAt ℂ g (f a) := by
    change AnalyticAt ℂ pp.symm (f a)
    exact pp.analyticAt_symm' hf.mem_toPartialHomeomorph_source cf hf.hasFDerivAt.fderiv
  exact ⟨e,he,g,gc,hf.to_localInverse,hf.localInverse_apply_image,hf.eventually_right_inverse⟩

theorem seed_complex_analytic_from_smooth_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ→E) (a : ℂ) (h : ContDiffAt ℂ 1 f a) : AnalyticAt ℂ f a := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  exact (h.eventually (by norm_num)).mono (fun _ ht=>ht.differentiableAt (by norm_num))

#print axioms seed_complex_local_inverse_smooth
#print axioms seed_complex_analytic_from_smooth_one
end
end LeanSuite.PPTSlot
