import Mathlib.NumberTheory.Harmonic.GammaDeriv

namespace Pratt
open Filter Set MeasureTheory Asymptotics
open scoped Topology
noncomputable section

/-- The original Euler constant is the negative log-moment of the
unit exponential measure; this is derived using two genuine
derivative formulas at Gamma(1), not a new analytic assumption. -/
theorem pratt_gamma_exponential_log_moment :
    (∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t))=-Real.eulerMascheroniConstant := by
  have k0 : 0<Complex.re (1:ℂ) := by norm_num
  have kEvent : ∀ᶠ z : ℂ in 𝓝 1, 0<Complex.re z :=
    (Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds k0))
  have d := (Complex.hasDerivAt_GammaIntegral k0).congr_of_eventuallyEq
    (kEvent.mono (fun z hz=>Complex.Gamma_eq_integral hz))
  have E := d.deriv.symm.trans Complex.hasDerivAt_Gamma_one.deriv
  change (∫ t : ℝ in Ioi 0, (t:ℂ) ^ ((1:ℂ)-1) * ((Real.log t:ℂ)*(Real.exp (-t):ℂ)))=
    (-(Real.eulerMascheroniConstant:ℂ)) at E
  simp only [sub_self,Complex.cpow_zero,one_mul,←Complex.ofReal_mul,integral_complex_ofReal,
    ←Complex.ofReal_neg,Complex.ofReal_inj] at E
  exact E

theorem pratt_gamma_exponential_log_integrable :
    IntegrableOn (fun t : ℝ=>Real.log t*Real.exp (-t)) (Ioi 0) := by
  let f : ℝ→ℂ := fun t=>Real.exp (-t)
  have fcon : Continuous f := Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have fB : f =O[𝓝[>] 0] fun x : ℝ=>x^(-(0:ℝ)) := by
    simp_rw [neg_zero,Real.rpow_zero]
    have E : f 0=(1:ℂ) := by simp [f]
    have T : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
      fcon.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
    rw [E] at T
    exact isBigO_const_of_tendsto T (by norm_num : (1:ℝ)≠0)
  have fT : f =O[atTop] fun x : ℝ=>x^(-(2:ℝ)) := by
    rw [←isBigO_norm_left]
    simp_rw [f,Complex.norm_real,isBigO_norm_left]
    simpa only [neg_one_mul] using
      (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ)<1) (-(2:ℝ))).isBigO
  have H := (mellin_hasDerivAt_of_isBigO_rpow (f:=f) (s:=(1:ℂ))
    (fcon.continuousOn.locallyIntegrableOn measurableSet_Ioi) fT (by norm_num) fB (by norm_num)).1
  have HC : IntegrableOn (fun t : ℝ=>((Real.log t * Real.exp (-t):ℝ):ℂ)) (Ioi 0) := by
    simpa [MellinConvergent,f,smul_eq_mul] using H
  unfold IntegrableOn at HC ⊢
  simpa only [RCLike.ofReal_re] using HC.re

#print axioms pratt_gamma_exponential_log_moment
#print axioms pratt_gamma_exponential_log_integrable
end
end Pratt
