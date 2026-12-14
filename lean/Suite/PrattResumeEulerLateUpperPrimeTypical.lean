import Suite.PrattResumeEulerLateUpperPrimeCount
import Suite.PrattResumePrimeDyadElementaryLower

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

theorem pratt_late_input_prime_dyad_eq (M : ℕ) :
    prattLateInputDyad true M=prattSparsePrimeDyad M := by
  simp [prattLateInputDyad,prattSparsePrimeDyad]

/-- Prime dyad normalization is unconditional: the only density used
is the checked elementary central-binomial lower bound of order M/log M. -/
theorem pratt_euler_late_upper_prime_dyad_typical :
    ∃ K : ℝ,Tendsto (fun M : ℕ=>((prattEulerLateDyadUpperErrors true M K).card:ℝ)/
      ((prattLateInputDyad true M).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,H⟩ := pratt_euler_late_upper_prime_dyad_count
  let c := Real.log 4/6
  have hc : 0<c := by unfold c; positivity
  refine ⟨K,?_⟩
  let L (M : ℕ) := Real.log (2*(M:ℝ))
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hLim : Tendsto (fun M : ℕ=>(190/c)*(L M)⁻¹ ^ (2:ℕ)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hL).pow 2).const_mul (190/c)
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [H,pratt_prime_dyad_count_elementary,eventually_ge_atTop (2:ℕ)] with M hErr hS hM
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hL0 : 0<L M := Real.log_pos (by
    have HH : (2:ℝ)≤M := by exact_mod_cast hM
    linarith)
  rw [←pratt_late_input_prime_dyad_eq] at hS
  have hS0 : 0<c*(M:ℝ)/L M := by positivity
  have hS' : c*(M:ℝ)/L M≤((prattLateInputDyad true M).card:ℝ) := hS
  have hErr' : ((prattEulerLateDyadUpperErrors true M K).card:ℝ)≤
      (2*(M:ℝ))*(95/(L M)^3) := by
    change _ ≤ (2*(M:ℝ))*(95/(Real.log (2*(M:ℝ)))^3)
    exact_mod_cast hErr
  apply (div_le_div_of_nonneg_left (by positivity) hS0 hS').trans
  apply (div_le_div_of_nonneg_right hErr' hS0.le).trans_eq
  field_simp [hc.ne',hM0.ne',hL0.ne']
  <;> ring

#print axioms pratt_euler_late_upper_prime_dyad_typical
end
end Pratt
