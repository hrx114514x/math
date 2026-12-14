import Suite.PrattV14CarmichaelOddPower
import Suite.PrattV14CarmichaelTwoPower
import Suite.PrattCarmichael
import Mathlib.Algebra.GCDMonoid.Finset

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000

theorem groupCarmichael_four : groupCarmichael 4=2 := by
  letI : NeZero 4 := ⟨by decide⟩
  have hU : groupCarmichael 4 ∣ 2 := by
    have H := Group.exponent_dvd_card (G := (ZMod 4)ˣ)
    rw [ZMod.card_units_eq_totient] at H
    exact H
  have Hpos : 0<groupCarmichael 4 := groupCarmichael_pos (by decide)
  have Hle := Nat.le_of_dvd (by decide : 0<2) hU
  have Hne : groupCarmichael 4 ≠ 1 := by
    intro H
    let u := ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 4)
    have Hpow : u^groupCarmichael 4=1 := Monoid.pow_exponent_eq_one u
    rw [H,pow_one] at Hpow
    have HE := congrArg (fun x : (ZMod 4)ˣ => (x : ZMod 4)) Hpow
    exact (by decide : (3:ZMod 4) ≠ 1) (by simpa only [u,ZMod.coe_unitOfCoprime,Units.val_one,Nat.cast_ofNat] using HE)
  omega

theorem groupCarmichael_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    groupCarmichael (p^k) = carBlock p k := by
  by_cases hp₂ : p=2
  · subst p
    by_cases hK₁ : k=1
    · subst k; simpa [carBlock] using (groupCarmichael_prime Nat.prime_two)
    by_cases hK₂ : k=2
    · subst k
      have H := groupCarmichael_four
      simpa [carBlock] using H
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤k by omega)
      rw [add_comm 3 j,groupCarmichael_two_power]
      simp [carBlock,show 3 ≤ j+3 by omega, show j+3-2=j+1 by omega]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 j,groupCarmichael_odd_prime_power hp (hp.odd_of_ne_two hp₂)]
    simp [carBlock,hp₂]

theorem groupCarmichael_prime_power_product (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p∈S,p.Prime) :
    groupCarmichael (∏ p ∈ S,p^e p) =
      S.lcm (fun p => groupCarmichael (p^e p)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hsub (q : ℕ) (hq : q∈S) : q.Prime := hS q (Finset.mem_insert_of_mem hq)
    have hcop : (p^e p).Coprime (∏ q ∈ S,q^e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hpq : p≠q := by intro H; exact hpS (H ▸ hq)
      exact Nat.coprime_pow_primes _ _ hp (hsub q hq) hpq
    have ha : 0<p^e p := pow_pos hp.pos _
    have hb : 0<∏ q ∈ S,q^e q := Finset.prod_pos (fun q hq => pow_pos (hsub q hq).pos _)
    rw [Finset.prod_insert hpS,Finset.lcm_insert,← hcop.lcm_eq_mul,groupCarmichael_lcm ha.ne' hb.ne',ih hsub]
    try rfl

/-- Actual all-modulus formula, using the exact prime factorization
    and every checked prime-power group exponent. -/
theorem groupCarmichael_prime_factorization {n : ℕ} (hn : 0<n) :
    groupCarmichael n = n.primeFactors.lcm (fun p => carBlock p (n.factorization p)) := by
  have Hprod : (∏ p∈n.primeFactors,p^n.factorization p) = n := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hn.ne'
  conv_lhs => rw [← Hprod]
  rw [groupCarmichael_prime_power_product (hS:=fun p hp => Nat.prime_of_mem_primeFactors hp)]
  apply Finset.lcm_congr rfl
  intro p hp
  have hk : 0<n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  exact groupCarmichael_prime_power (Nat.prime_of_mem_primeFactors hp) hk

#print axioms groupCarmichael_prime_power
#print axioms groupCarmichael_prime_factorization
end
end Pratt
