import Suite.RankV10MultiPolynomialPolarization
import Mathlib.Analysis.Analytic.Uniqueness

open Filter
open scoped Topology
namespace PPTRank

/-- Homogeneous polynomial coefficients restricted to the conjugate
diagonal and a real radial parameter, viewed as an actual scalar
analytic series with complex-valued coefficients. -/
noncomputable def conjugate_radial_series {σ : Type*}
    (P : ℕ → MvPolynomial (σ × Bool) ℂ) (z : σ → ℂ) :
    FormalMultilinearSeries ℝ ℝ ℂ :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
    (MvPolynomial.eval (fun i => if i.2 then z i.1 else star (z i.1)) (P k))

/-- Analytic uniqueness along real rays forces every homogeneous
polynomial component to vanish off the conjugate diagonal as well.
This crosses the finite-polynomial barrier, using a convergent
power-series hypothesis along each ray and actual analytic uniqueness.
The existence of these radial expansions from a general holomorphic
chart and the Zariski-density argument are separate geometric inputs. -/
theorem analytic_conjugate_radial_polarization
    {σ : Type*} [Fintype σ] (P : ℕ → MvPolynomial (σ × Bool) ℂ)
    (f : (σ → ℂ) → ℝ → ℂ)
    (series : ∀ z, HasFPowerSeriesAt (f z) (conjugate_radial_series P z) 0)
    (vanish : ∀ z, f z =ᶠ[𝓝 0] 0) :
    ∀ k, P k = 0 := by
  intro k
  apply all_polynomial_conjugate_diagonals_are_determining
  intro z
  have hs : conjugate_radial_series P z = 0 :=
    (series z).eq_zero_of_eventually (vanish z)
  have he := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℂ => q k (fun _ => 1)) hs
  simpa [conjugate_radial_series, ContinuousMultilinearMap.mkPiRing_apply] using he

#print axioms analytic_conjugate_radial_polarization
end PPTRank
