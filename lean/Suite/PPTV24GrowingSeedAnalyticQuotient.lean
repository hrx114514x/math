import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace LeanSuite.PPTSlot
open scoped Topology NNReal
open Filter Metric Set
noncomputable section

theorem seed_removable_complex_quotient_aux {f : ℂ→ℂ} {c : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] c,DifferentiableAt ℂ f z) (hc : ContinuousAt f c) :
    AnalyticAt ℂ f c := by
  obtain ⟨R,hR,hRs⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).mem_iff.1 hd
  lift R to ℝ≥0 using hR.le
  have H : ContinuousOn f (closedBall c R) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_ne z c with (rfl|h)
    · exact hc
    · exact (hRs ⟨hz,h⟩).continuousAt
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (countable_singleton c) H
    (fun z hz=>hRs (diff_subset_diff_left ball_subset_closedBall hz)) hR).analyticAt

theorem seed_analytic_divide_single_zero (f : ℂ→ℂ) (d : ℂ)
    (ha : AnalyticAt ℂ f 0) (h0 : f 0=0) (hd : HasDerivAt f d 0) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 0 ∧ g 0=d ∧ ∀ v, f v=v*g v := by
  let g (z : ℂ) := if z=0 then d else z⁻¹*f z
  have g0 : g 0=d := by simp [g]
  have punct : ∀ᶠ z in 𝓝[≠] (0:ℂ), z≠0 := self_mem_nhdsWithin
  have dif : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [punct,(Complex.analyticAt_iff_eventually_differentiableAt.mp ha).filter_mono nhdsWithin_le_nhds] with z nz df
    have H : DifferentiableAt ℂ (fun v=>v⁻¹*f v) z := (differentiableAt_id.inv nz).mul df
    apply H.congr_of_eventuallyEq
    filter_upwards [continuous_id.continuousAt.eventually_ne nz] with v nv
    have n : v≠0 := nv
    simp [g,n]
  have c : ContinuousAt g 0 := by
    rw [←continuousWithinAt_compl_self]
    change Tendsto g (𝓝[≠] 0) (𝓝 (g 0))
    rw [g0]
    have H := hd.tendsto_slope_zero
    simp only [zero_add,h0,sub_zero,smul_eq_mul] at H
    exact H.congr' (punct.mono (fun v hv=>by simp [g,hv]))
  refine ⟨g,seed_removable_complex_quotient_aux dif c,g0,?_⟩
  intro v
  by_cases v0 : v=0
  · subst v
    simp [h0]
  · simp [g,v0,←mul_assoc,mul_inv_cancel₀]

#print axioms seed_analytic_divide_single_zero
end
end LeanSuite.PPTSlot
