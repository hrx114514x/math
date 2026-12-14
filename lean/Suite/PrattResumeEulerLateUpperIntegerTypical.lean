import Suite.PrattResumeEulerLateUpperIntegerDyad

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section

theorem pratt_late_input_integer_dyad_card (M : ℕ) :
    (prattLateInputDyad false M).card=M := by
  simp [prattLateInputDyad,Nat.card_Ioc]
  omega

theorem pratt_euler_late_upper_integer_dyad_typical :
    ∃ K : ℝ,Tendsto (fun M : ℕ=>((prattEulerLateDyadUpperErrors false M K).card:ℝ)/
      ((prattLateInputDyad false M).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,H⟩ := pratt_euler_late_upper_integer_dyad
  refine ⟨K,?_⟩
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  have hLim := (tendsto_inv_atTop_zero.comp hT).const_mul (12160:ℝ)
  rw [mul_zero] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with M hM hM2
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  rw [pratt_late_input_integer_dyad_card]
  apply (div_le_iff₀ hM0).mpr
  convert hM using 1
  dsimp only [Function.comp_apply]
  ring

#print axioms pratt_euler_late_upper_integer_dyad_typical
end
end Pratt
