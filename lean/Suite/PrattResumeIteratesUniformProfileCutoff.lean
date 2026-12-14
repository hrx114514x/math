import Suite.PrattResumeIteratesElementaryPrimeCount

namespace Pratt
open Filter
noncomputable section

/-- The exact profile conversion of the manuscript: a uniform upper
bound on log(1+ω(m)) buys a slightly farther literal prime cutoff for
b(m) and m/φ(m). Elementary Mertens suffices for the prime-count
comparison; the separate Mertens product limit is not assumed here. -/
theorem pratt_profile_upper_from_log_omega_uniform (A ε : ℝ) (hA : 0≤A) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0≤a → a≤A → ∀ m : ℕ, 0<m →
      Real.log (1+(m.primeFactors.card:ℝ))≤a*T →
      let Y := ⌊Real.exp ((a+ε)*T)⌋₊
      prattLcmReach m<Y ∧ (m:ℝ)/(m.totient:ℝ)≤prattProfileEulerProduct Y := by
  let D := 2*prattLabelMertensError+1
  have E := pratt_label_mertens_error_nonneg
  have H1 := (tendsto_exp_mul_div_rpow_atTop 1 ε he).eventually_gt_atTop (Real.exp D*(A+ε))
  have H2 := eventually_ge_atTop ((D+1)/ε)
  filter_upwards [H1,H2,eventually_ge_atTop (1:ℝ)] with T hE hScale hT
  intro a a0 aA m hm hω
  let t := (a+ε)*T
  let Y := ⌊Real.exp t⌋₊
  have T0 : 0<T := by linarith
  have tLB : D+1≤t := by
    have h := (div_le_iff₀ he).mp hScale
    dsimp [t]
    nlinarith only [h,mul_nonneg a0 T0.le]
  have t1 : 1≤t := by dsimp [D] at tLB; linarith
  have t0 : 0<t := by linarith
  have hY : 2≤Y := by
    apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    exact (by linarith [Real.add_one_le_exp t] : (2:ℝ)≤Real.exp t)
  have L := pratt_profile_prime_count_from_mertens t (by dsimp [D] at tLB; linarith)
  change Real.exp (t-D)/t≤((prattProfilePrimeCut Y).card:ℝ) at L
  have d0 : 0<Real.exp D := Real.exp_pos _
  have H : Real.exp D*(A+ε)*T<Real.exp (ε*T) := by
    change Real.exp D*(A+ε)<Real.exp (ε*T)/T^1 at hE
    rw [Real.rpow_one] at hE
    exact (lt_div_iff₀ T0).mp hE
  have dT : Real.exp D*t<Real.exp (ε*T) := by
    have h : t≤(A+ε)*T := by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_right aA T0.le]
    have hh := mul_le_mul_of_nonneg_left h d0.le
    exact hh.trans_lt (by simpa only [mul_assoc] using H)
  have Hcut : Real.exp (a*T)<Real.exp (t-D)/t := by
    apply (lt_div_iff₀ t0).mpr
    have e : Real.exp (t-D)=Real.exp (a*T)*(Real.exp (ε*T)/Real.exp D) := by
      rw [Real.exp_sub,(show t=a*T+ε*T by dsimp [t]; ring),Real.exp_add,mul_div_assoc]
    rw [e]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ d0).mpr (by simpa [mul_comm] using dT)) (Real.exp_pos _)
  have E' := Real.exp_le_exp.mpr hω
  rw [Real.exp_log (by positivity : 0<1+(m.primeFactors.card:ℝ))] at E'
  have hcount : ((m.primeFactors.card:ℕ):ℝ)<((prattProfilePrimeCut Y).card:ℝ) :=
    (by linarith only [E'] : (m.primeFactors.card:ℝ)≤Real.exp (a*T)).trans_lt (Hcut.trans_le L)
  exact pratt_profile_above_prime_count_envelopes hm hY (by exact_mod_cast hcount)

#print axioms pratt_profile_upper_from_log_omega_uniform
end
end Pratt
