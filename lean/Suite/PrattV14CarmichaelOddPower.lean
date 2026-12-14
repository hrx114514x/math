import Suite.PrattV14CarmichaelDepth
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain
import Mathlib.NumberTheory.Multiplicity

namespace Pratt
noncomputable section
set_option maxHeartbeats 600000

theorem groupCarmichael_prime {p : ℕ} (hp : p.Prime) : groupCarmichael p=p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  change Monoid.exponent (ZMod p)ˣ = _
  rw [IsCyclic.exponent_eq_card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]

/-- Actual unit-group exponent for every odd prime power, from the
    cyclic prime quotient and a p-adic witness 1+p (LTE). -/
theorem groupCarmichael_odd_prime_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    groupCarmichael (p^(j+1)) = p^j*(p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  let L := p^(j+1)
  letI : NeZero L := ⟨pow_ne_zero _ hp.ne_zero⟩
  let N := groupCarmichael L
  have nPos : 0<N := groupCarmichael_pos (pow_pos hp.pos _)
  have hUpper : N ∣ p^j*(p-1) := by
    have H := Group.exponent_dvd_card (G := (ZMod L)ˣ)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp] at H
  have hpD : p∣L := by
    simpa only [pow_one] using (pow_dvd_pow p (show 1≤j+1 by omega))
  have hD₁ : p-1 ∣ N := by
    rw [← groupCarmichael_prime hp]
    exact MonoidHom.exponent_dvd (ZMod.unitsMap_surjective hpD)
  have hnp : ¬p∣p+1 := by
    intro H
    have Hd := Nat.dvd_sub H (dvd_refl p)
    rw [Nat.add_sub_cancel_left] at Hd
    exact hp.not_dvd_one Hd
  let u := ZMod.unitOfCoprime (p+1) (hp.coprime_pow_of_not_dvd hnp : Nat.Coprime (p+1) L)
  have Hu : u^N=1 := Monoid.pow_exponent_eq_one u
  have HH := congrArg (fun z : (ZMod L)ˣ => (z : ZMod L)) Hu
  simp only [Units.val_pow_eq_pow_val,Units.val_one,u,ZMod.coe_unitOfCoprime] at HH
  have HM : (p+1)^N ≡ 1 [MOD L] :=
    (ZMod.eq_iff_modEq_nat L).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using HH)
  have Hp := hp.pos
  have hPow : 1 < (p+1)^N := by
    have H := Nat.pow_lt_pow_left (show 1<p+1 by omega) nPos.ne'
    simpa using H
  have hDiv : L ∣ (p+1)^N-1 := (Nat.modEq_iff_dvd' hPow.le).mp HM.symm
  have hV := (padicValNat_dvd_iff_le (show (p+1)^N-1≠0 by omega)).mp hDiv
  have LTE := padicValNat.pow_sub_pow ho (show 1<p+1 by omega)
    (show p∣p+1-1 by simp) hnp nPos.ne'
  simp only [Nat.add_sub_cancel,one_pow,padicValNat_self] at LTE
  change j+1 ≤ padicValNat p ((p+1)^N-1) at hV
  rw [LTE] at hV
  have hD₂ : p^j ∣ N := (padicValNat_dvd_iff_le nPos.ne').mpr (by omega)
  have hcop : p.Coprime (p-1) := by
    conv_lhs => rw [show p=(p-1)+1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact Nat.dvd_antisymm hUpper ((hcop.pow_left j).mul_dvd_of_dvd_of_dvd hD₂ hD₁)

#print axioms groupCarmichael_prime
#print axioms groupCarmichael_odd_prime_power
end
end Pratt
