import Suite.PrattResumeEulerTimeRelative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_time_power_exp_decay (T : ℕ→ℝ) (hT : Tendsto T atTop atTop)
    (δ C : ℝ) (hδ : 0<δ) (j : ℕ) :
    Tendsto (fun Q=>C*(T Q)^j*Real.exp (-δ*T Q)) atTop (𝓝 0) := by
  have H := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (hT.atTop_mul_const hδ)).const_mul (C/δ^j)
  rw [mul_zero] at H
  convert H using 1
  funext x
  dsimp only [Function.comp_apply]
  rw [show -(T x*δ) = -δ*T x by ring,mul_pow]
  field_simp [hδ.ne']
  <;> ring

/-- The two deterministic late exceptional rates vanish together;
the rest of the final corollary's error budget is the early mass term. -/
theorem pratt_time_late_rates_vanish (T : ℕ→ℝ) (hT : Tendsto T atTop atTop)
    (δ H₁ H₂ : ℝ) (hδ : 0<δ) :
    Tendsto (fun Q=>H₁*(T Q)^5*Real.exp (-δ*T Q)+H₂*(T Q)^2*Real.exp (-δ*T Q))
      atTop (𝓝 0) := by
  have H := (pratt_time_power_exp_decay T hT δ H₁ hδ 5).add
    (pratt_time_power_exp_decay T hT δ H₂ hδ 2)
  simpa using H

#print axioms pratt_time_late_rates_vanish
end
end Pratt
