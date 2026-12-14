import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
namespace Pratt
open scoped Interval
noncomputable section

theorem pratt_label_depth_beta_power {z y : ℂ} (hz : 0<z.re) (hy : 0<y.re)
    (u : ℝ) (hu : 0<u) :
    z*(∫ t in (0:ℝ)..u,(t:ℂ)^(z-1)*((u:ℂ)-(t:ℂ))^y)=
      (Complex.Gamma (1+z)*Complex.Gamma (1+y)/Complex.Gamma (1+z+y))*(u:ℂ)^(z+y) := by
  have hz₀ : z≠0 := by
    intro h
    rw [h,Complex.zero_re] at hz
    exact (lt_irrefl _ hz)
  have hY : 0<(1+y).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hZ' : 0<(z+(1+y)).re := by rw [Complex.add_re]; linarith
  have hNz : Complex.Gamma (z+(1+y))≠0 := Complex.Gamma_ne_zero (by
    intro n h
    have hh := congrArg Complex.re h
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hBeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hz hY
  have hB : Complex.betaIntegral z (1+y)=
      Complex.Gamma z*Complex.Gamma (1+y)/Complex.Gamma (z+(1+y)) := by
    apply (eq_div_iff hNz).mpr
    rw [mul_comm]
    exact hBeta.symm
  calc
    _ = z*((u:ℂ)^(z+(1+y)-1)*Complex.betaIntegral z (1+y)) := by
      congr 1
      simpa only [add_sub_cancel_left] using Complex.betaIntegral_scaled z (1+y) hu
    _ = _ := by
      have hg : Complex.Gamma (1+z)=z*Complex.Gamma z := by
        rw [add_comm (1:ℂ) z,Complex.Gamma_add_one z hz₀]
      rw [hB,hg,show z+(1+y)-1=z+y by ring,show z+(1+y)=1+z+y by ring]
      ring

#print axioms pratt_label_depth_beta_power
end
end Pratt
