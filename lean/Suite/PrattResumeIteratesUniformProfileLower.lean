import Suite.PrattResumeIteratesUniformProfileCutoff

namespace Pratt
open Filter
noncomputable section

/-- A uniform lower profile, with the correct literal floor cutoff.
The logarithmic error conversion uses only the proved prime-count
bound and no separate analytic input. -/
theorem pratt_profile_lower_from_log_lcm_uniform (A ε : ℝ) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0≤a → a≤A → ∀ m : ℕ, 0<m →
      a*T≤Real.log ((prattLcmReach m:ℕ):ℝ) →
      let Y := ⌊Real.exp (a*T)⌋₊
      (a-ε)*T≤Real.log (1+(m.primeFactors.card:ℝ)) ∧
        prattProfileEulerProduct Y≤(m:ℝ)/(m.totient:ℝ) := by
  let D := 2*prattLabelMertensError+1
  have H1 := (tendsto_exp_mul_div_rpow_atTop 1 ε he).eventually_gt_atTop (Real.exp D*A)
  have H2 := eventually_ge_atTop ((D+1)/ε)
  filter_upwards [H1,H2,eventually_ge_atTop (1:ℝ)] with T hE hScale hT
  intro a a0 aA m hm hb
  let t := a*T
  let Y := ⌊Real.exp t⌋₊
  have T0 : 0<T := by linarith
  have b0 : 0<((prattLcmReach m:ℕ):ℝ) := by
    have H := (pratt_lcm_reach_iff hm 1).mpr ((pratt_lcm_up_to_dvd_iff _ _).mpr (by
      intro n h1 h2
      have E : n=1 := by omega
      rw [E]
      exact one_dvd _))
    exact_mod_cast (by omega : 0<prattLcmReach m)
  have YB : Y≤prattLcmReach m := by
    apply Nat.floor_le_of_le
    exact (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log b0)
  obtain ⟨hCard,hRatio⟩ := pratt_profile_below_lcm_envelopes hm YB
  refine ⟨?_,hRatio⟩
  by_cases hε : a≤ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε) T0.le).trans
      (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have tLB : D+1≤t := by
    have h := (div_le_iff₀ he).mp hScale
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hε)) T0.le)
  have e0 := pratt_label_mertens_error_nonneg
  have t0 : 0<t := by dsimp [D] at tLB; linarith
  have L := pratt_profile_prime_count_from_mertens t (by dsimp [D] at tLB; linarith)
  change Real.exp (t-D)/t≤((prattProfilePrimeCut Y).card:ℝ) at L
  have d0 := Real.exp_pos D
  have H : Real.exp D*A*T<Real.exp (ε*T) := by
    change Real.exp D*A<Real.exp (ε*T)/T^1 at hE
    rw [Real.rpow_one] at hE
    exact (lt_div_iff₀ T0).mp hE
  have dT : Real.exp D*t<Real.exp (ε*T) := by
    have h : t≤A*T := mul_le_mul_of_nonneg_right aA T0.le
    exact (mul_le_mul_of_nonneg_left h d0.le).trans_lt (by simpa only [mul_assoc] using H)
  have Hcut : Real.exp ((a-ε)*T)<Real.exp (t-D)/t := by
    apply (lt_div_iff₀ t0).mpr
    have e : Real.exp (t-D)=Real.exp ((a-ε)*T)*(Real.exp (ε*T)/Real.exp D) := by
      rw [Real.exp_sub,(show t=(a-ε)*T+ε*T by dsimp [t]; ring),Real.exp_add,mul_div_assoc]
    rw [e]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ d0).mpr (by simpa [mul_comm] using dT)) (Real.exp_pos _)
  have hCnt : ((prattProfilePrimeCut Y).card:ℝ)≤1+(m.primeFactors.card:ℝ) := by
    have K : ((prattProfilePrimeCut Y).card:ℝ)≤(m.primeFactors.card:ℝ) := by exact_mod_cast hCard
    linarith
  have Hexp := (Hcut.trans_le (L.trans hCnt)).le
  rw [←Real.exp_log (by positivity : 0<1+(m.primeFactors.card:ℝ))] at Hexp
  exact Real.exp_le_exp.mp Hexp

#print axioms pratt_profile_lower_from_log_lcm_uniform
end
end Pratt
