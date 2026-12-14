import Suite.PrattResumeIteratesEarlyUpperJoint

namespace Pratt
open Filter
open scoped Topology
noncomputable section

/-- One extra endpoint in a real dyad has vanishing weight in
each actual probability space, with no PNT input. -/
theorem pratt_early_input_dyad_inverse_card_tendsto (primeOnly : Bool) :
    Tendsto (fun M : ℕ=>((prattLateInputDyad primeOnly M).card:ℝ)⁻¹) atTop (𝓝 0) := by
  cases primeOnly
  · simp only [pratt_early_integer_sample_card]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · let c := Real.log 4/6
    have c0 : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have X : Tendsto (fun M : ℕ=>2*(M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have L := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp X).const_mul (2/c)
    have E : Tendsto (fun M : ℕ=>Real.log (2*(M:ℝ))/(c*(M:ℝ))) atTop (𝓝 0) := by
      rw [mul_zero] at L
      refine L.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
      have m0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
      change (2/c)*(Real.log (2*(M:ℝ))/(2*(M:ℝ)))=Real.log (2*(M:ℝ))/(c*(M:ℝ))
      field_simp [m0.ne',c0.ne'] <;> ring
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E
      (Eventually.of_forall (fun _=>by positivity))
    filter_upwards [pratt_prime_dyad_count_elementary,eventually_ge_atTop (1:ℕ)] with M hM hm
    have m0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have l0 : 0<Real.log (2*(M:ℝ)) := Real.log_pos (by linarith [show (1:ℝ)≤M by exact_mod_cast hm])
    have S : prattSparsePrimeDyad M=prattLateInputDyad true M := by
      simp [prattSparsePrimeDyad,prattLateInputDyad]
    rw [S] at hM
    have D := one_div_le_one_div_of_le (div_pos (mul_pos c0 m0) l0) hM
    simpa only [one_div,inv_div] using D

#print axioms pratt_early_input_dyad_inverse_card_tendsto
end
end Pratt
