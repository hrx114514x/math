import Suite.PrattResumeIteratesUniformProfileLower

namespace Pratt
open Filter
noncomputable section

/-- Deterministic simultaneous conversion in the original profile
theorem. Two inputs on the same attained integer are sufficient: the
lower lcm profile and upper distinct-prime profile. The normalized
Euler-product limit is an explicit analytic input. The conclusion
and its threshold are uniform over every attained integer and every
profile ordinate, including ordinates approaching zero. -/
theorem pratt_profile_three_uniform_from_two_envelopes (A ε K : ℝ)
    (hA : 0≤A) (he : 0<ε) (hK : 0<K)
    (hM : ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in atTop,
      |prattProfileEulerProduct ⌊Real.exp t⌋₊ / t - K|≤η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0≤a → a≤A →
      ∀ m : ℕ, 0<m →
      (a-δ)*T≤Real.log ((prattLcmReach m:ℕ):ℝ) →
      Real.log (1+(m.primeFactors.card:ℝ))≤(a+δ)*T →
      |Real.log ((prattLcmReach m:ℕ):ℝ)/T-a|≤ε ∧
      |Real.log (1+(m.primeFactors.card:ℝ))/T-a|≤ε ∧
      |((m:ℝ)/(m.totient:ℝ))/T-K*a|≤ε := by
  let δ := min 1 (ε/(4*(K+A+1)))
  have den0 : 0<4*(K+A+1) := by linarith
  have hd : 0<δ := lt_min zero_lt_one (div_pos he den0)
  have hd1 : δ≤1 := min_le_left _ _
  have hdBound : δ*(4*(K+A+1))≤ε := (le_div_iff₀ den0).mp (min_le_right _ _)
  have δK : 0≤δ*K := mul_nonneg hd.le hK.le
  have δA : 0≤δ*A := mul_nonneg hd.le hA
  have δδ : δ*δ≤δ := by simpa using mul_le_mul_of_nonneg_left hd1 hd.le
  have margin : 2*δ≤ε := by nlinarith only [hdBound,δK,δA,hd.le]
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hM δ hd)
  let Z := max 1 B
  refine ⟨δ,hd,?_⟩
  filter_upwards [pratt_profile_lower_from_log_lcm_uniform A δ hd,
    pratt_profile_upper_from_log_omega_uniform (A+δ) δ (by linarith) hd,
    eventually_ge_atTop (Z/δ), eventually_ge_atTop (1:ℝ)] with T hL hU hScale hT
  intro a a0 aA m hm hLower hUpper
  have T0 : 0<T := by linarith
  have TScale : Z≤δ*T := by
    have H := (div_le_iff₀ hd).mp hScale
    simpa only [mul_comm] using H
  have b0 : 0<((prattLcmReach m:ℕ):ℝ) := by
    have H := (pratt_lcm_reach_iff hm 1).mpr ((pratt_lcm_up_to_dvd_iff _ _).mpr (by
      intro n h1 h2
      have E : n=1 := by omega
      rw [E]
      exact one_dvd _))
    exact_mod_cast (by omega : 0<prattLcmReach m)
  have b1 : (1:ℝ)≤((prattLcmReach m:ℕ):ℝ) := by
    exact_mod_cast (by exact_mod_cast b0 : 0<prattLcmReach m)
  have bN := Real.log_nonneg b1
  let up := (a+δ+δ)*T
  let Q := ⌊Real.exp up⌋₊
  have Hup := hU (a+δ) (by linarith) (by linarith) m hm hUpper
  change prattLcmReach m<Q ∧ (m:ℝ)/(m.totient:ℝ)≤prattProfileEulerProduct Q at Hup
  have ub : ((prattLcmReach m:ℕ):ℝ)≤Real.exp up := by
    have R : ((prattLcmReach m:ℕ):ℝ)≤(Q:ℝ) := by exact_mod_cast Hup.1.le
    exact R.trans (Nat.floor_le (Real.exp_pos _).le)
  have bup := Real.log_le_log b0 ub
  rw [Real.log_exp] at bup
  have logB : |Real.log ((prattLcmReach m:ℕ):ℝ)/T-a|≤ε := by
    apply abs_le.mpr
    constructor
    · have H := (le_div_iff₀ T0).mpr hLower
      linarith only [H,margin,hd.le]
    · have H : Real.log ((prattLcmReach m:ℕ):ℝ)/T≤a+δ+δ := (div_le_iff₀ T0).mpr bup
      linarith only [H,margin]
  have hLow : (a-δ-δ)*T≤Real.log (1+(m.primeFactors.card:ℝ)) := by
    by_cases H : a≤δ
    · have n : (a-δ-δ)*T≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) T0.le
      exact n.trans (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    · exact (hL (a-δ) (by linarith) (by linarith) m hm hLower).1
  have logW : |Real.log (1+(m.primeFactors.card:ℝ))/T-a|≤ε := by
    apply abs_le.mpr
    constructor
    · have H := (le_div_iff₀ T0).mpr hLow
      linarith only [H,margin]
    · have H := (div_le_iff₀ T0).mpr hUpper
      linarith only [H,margin,hd.le]
  refine ⟨logB,logW,abs_le.mpr ⟨?_,?_⟩⟩
  · by_cases H : a≤2*δ
    · have hk := mul_le_mul_of_nonneg_left H hK.le
      have nn : 0≤((m:ℝ)/(m.totient:ℝ))/T := by positivity
      nlinarith only [hk,nn,hdBound,δK,δA,hd.le]
    · let dn := (a-δ)*T
      let Y := ⌊Real.exp dn⌋₊
      have hn : Z≤dn := TScale.trans (mul_le_mul_of_nonneg_right (by linarith) T0.le)
      have dn0 : 0<dn := lt_of_lt_of_le zero_lt_one ((le_max_left 1 B).trans hn)
      have lowP := (hL (a-δ) (by linarith) (by linarith) m hm hLower).2
      change prattProfileEulerProduct Y≤(m:ℝ)/(m.totient:ℝ) at lowP
      have ML := (abs_le.mp (hB dn ((le_max_right 1 B).trans hn))).1
      have hl : (K-δ)*dn≤prattProfileEulerProduct Y := by
        apply (le_div_iff₀ dn0).mp
        linarith only [ML]
      have final : (K-δ)*(a-δ)≤((m:ℝ)/(m.totient:ℝ))/T := by
        apply (le_div_iff₀ T0).mpr
        simpa only [dn,mul_assoc] using hl.trans lowP
      have δa := mul_le_mul_of_nonneg_left aA hd.le
      nlinarith only [final,δa,hdBound,δK,δA,hd.le,sq_nonneg δ]
  · have hn : Z≤up := TScale.trans (mul_le_mul_of_nonneg_right (by linarith) T0.le)
    have up0 : 0<up := lt_of_lt_of_le zero_lt_one ((le_max_left 1 B).trans hn)
    have MU := (abs_le.mp (hB up ((le_max_right 1 B).trans hn))).2
    have hu : prattProfileEulerProduct Q≤(K+δ)*up := by
      apply (div_le_iff₀ up0).mp
      linarith only [MU]
    have final : ((m:ℝ)/(m.totient:ℝ))/T≤(K+δ)*(a+δ+δ) := by
      apply (div_le_iff₀ T0).mpr
      simpa only [up,mul_assoc] using Hup.2.trans hu
    have δa := mul_le_mul_of_nonneg_left aA hd.le
    nlinarith only [final,δa,hdBound,δK,δA,hd.le,δδ]

#print axioms pratt_profile_three_uniform_from_two_envelopes
end
end Pratt
