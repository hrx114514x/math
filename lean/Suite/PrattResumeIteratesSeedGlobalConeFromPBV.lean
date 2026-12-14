import Suite.PrattResumeIteratesSeedGlobalCone
import Suite.PrattResumeIteratesSeedTwoGains

namespace Pratt
open Filter Set MeasureTheory Classical
open scoped Topology BigOperators Interval
noncomputable section
set_option maxHeartbeats 5500000

/-- Actual literal cone induction of iterates §2, without a supplied
fixed-depth moment, base, or assumed choice of successful spread. -/
theorem pratt_seed_global_dyadic_cone_from_P_BV
    (hP : PrattProgressionP) (hBV : PrattIteratesDyadicBV)
    (η δ γ lo hi D : ℝ) (admit : ℝ→Prop)
    (hη : 0<η) (hδ : 0≤δ) (hγ : 0<γ) (hγ1 : γ≤1)
    (hlo : 0<lo) (hhi : lo<hi)
    (hFlo : γ<lo*(1-Real.log lo)) (hFhi : γ<hi*(1-Real.log hi)) :
    PrattIteratesLiteralDyadicInduction η δ γ lo hi D admit := by
  have hhi0 := hlo.trans hhi
  obtain ⟨θ,hθ,hθ1,hLower,hUpper⟩ := pratt_seed_two_spreads_actual_gain lo hi γ hlo hhi0 hγ hFlo hFhi
  obtain ⟨K₁,a₁,b₁,hK₁,hb₁,hba₁,ha₁,hP₁,hG₁⟩ := hLower
  obtain ⟨K₂,a₂,b₂,hK₂,hb₂,hba₂,ha₂,hP₂,hG₂⟩ := hUpper
  have hPL := Real.log_lt_log (hb₁.trans hba₁) hP₁
  rw [Real.log_exp] at hPL
  have hPR := Real.log_lt_log (Real.exp_pos _) hP₂
  rw [Real.log_exp] at hPR
  have hL := (lt_div_iff₀ hlo).mp hPL
  have hR := (div_lt_iff₀ hhi0).mp hPR
  exact pratt_seed_global_dyadic_cone_from_spreads hP hBV η δ γ lo hi D θ admit hη hδ hγ.le hγ1 hlo hhi
    hθ hθ1 K₁ K₂ b₁ a₁ b₂ a₂ hK₁ hK₂ hb₁ hba₁ ha₁ hb₂ hba₂ ha₂ hG₁ hG₂
    (by nlinarith only [hL]) (by nlinarith only [hR])

#print axioms pratt_seed_global_dyadic_cone_from_P_BV
end
end Pratt
