import Suite.PrattV40QuantitativeLogStarTower

namespace QuantitativePratt
open Filter Classical
noncomputable section

theorem source_logstar_rate_exact (F : ℕ) (rho : ℝ) (hρ : 0 < rho) :
    let γ := Real.log (1+rho)/10
    0 < γ ∧
      (1/(8*(1+rho)))*Real.exp (γ*F) ≤ (1+rho)^(F/10)/8 := by
  intro γ
  have hr : 0 < Real.log (1+rho) := Real.log_pos (by linarith)
  refine ⟨by dsimp [γ]; positivity,?_⟩
  let k := F/10
  have hF : (F:ℝ) ≤ 10*(k:ℝ)+10 := by exact_mod_cast (show F ≤ 10*k+10 by dsimp [k]; omega)
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hExp : γ*F ≤ ((k:ℝ)+1)*Real.log (1+rho) := by
    have H := mul_le_mul_of_nonneg_left hF hγ
    dsimp [γ] at *
    nlinarith
  have hE := (Real.exp_le_exp).mpr hExp
  rw [add_mul,Real.exp_add,Real.exp_nat_mul,one_mul,Real.exp_log (by linarith)] at hE
  have hden : 0 < 8*(1+rho) := by positivity
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ hden).mpr
  exact hE.trans_eq (by ring)

#print axioms source_logstar_rate_exact
end
end QuantitativePratt
