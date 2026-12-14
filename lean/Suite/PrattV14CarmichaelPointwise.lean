import Suite.PrattV14CarmichaelValuations
import Mathlib.Data.Nat.Log

namespace Pratt
noncomputable section
set_option maxHeartbeats 650000

theorem groupCarmichael_even_gt_two {n : ℕ} (hn : 2<n) :
    Even (groupCarmichael n) := by
  letI : Fact (1<n) := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  have he : orderOf (-1 : (ZMod n)ˣ) = 2 := by
    rw [← orderOf_units, Units.coe_neg_one, orderOf_neg_one, ringChar.eq (ZMod n) n, if_neg hn.ne']
  rw [even_iff_two_dvd,← he]
  exact Monoid.order_dvd_exponent (-1 : (ZMod n)ˣ)

theorem phi_even_le_half (n : ℕ) (he : Even n) : n.totient ≤ n/2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,hm⟩ := even_iff_two_dvd.mp he
    by_cases H : m=0
    · subst m
      rw [hm]
      simp
    · have h₁ : m<n := by omega
      have h₂ : n/2=m := by omega
      rw [h₂,hm]
      by_cases hd : 2∣m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hd]
        have H₀ := ih m h₁ (even_iff_two_dvd.mpr hd)
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hd]
        simpa using Nat.totient_le m

theorem groupCarmichael_even_le_half {n : ℕ} (hn : 0<n) (he : Even n) :
    groupCarmichael n ≤ n/2 :=
  (groupCarmichael_le_totient hn).trans (phi_even_le_half n he)

theorem groupCarmichael_even_depth_log {n : ℕ} (hn : 0<n) (he : Even n) :
    groupCarmichaelDepth n ≤ Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases H : n≤2
    · have hN : n=2 := by obtain ⟨k,hk⟩ := he; omega
      subst n
      have H₀ := groupCarmichaelDepth_le_pred (by decide : 0<2)
      have HL : 1≤Nat.log 2 2 := Nat.le_log_of_pow_le (by decide) (by decide)
      exact H₀.trans HL
    · have h₂ : 2<n := by omega
      have hn₁ : 1<n := by omega
      have hφ := ih _ (groupCarmichael_decreases hn₁) (groupCarmichael_pos hn)
        (groupCarmichael_even_gt_two h₂)
      have Hφ := Nat.log_mono_right (b:=2) (groupCarmichael_even_le_half hn he)
      rw [Nat.log_div_base] at Hφ
      rw [groupCarmichaelDepth_step hn₁]
      have hLog : 1≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using h₂.le)
      omega

/-- The unconditional logarithmic true stopping-time bound cited by the
    high-prime-power exceptional-set argument, with explicit base 2. -/
theorem groupCarmichael_depth_log {n : ℕ} (hn : 0<n) :
    groupCarmichaelDepth n ≤ 1+Nat.log 2 n := by
  by_cases H : n≤2
  · have H₀ := groupCarmichaelDepth_le_pred hn
    omega
  · have h₂ : 2<n := by omega
    have hn₁ : 1<n := by omega
    rw [groupCarmichaelDepth_step hn₁]
    exact Nat.add_le_add_left
      ((groupCarmichael_even_depth_log (groupCarmichael_pos hn) (groupCarmichael_even_gt_two h₂)).trans
        (Nat.log_mono_right (b:=2) (groupCarmichael_decreases hn₁).le)) _

#print axioms groupCarmichael_even_depth_log
#print axioms groupCarmichael_depth_log
end
end Pratt
