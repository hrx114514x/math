import Suite.PrattV14CarmichaelLcm
import Suite.PrattV14CarmichaelTwoArithmetic

namespace Pratt
noncomputable section
set_option maxHeartbeats 500000

/-- Actual unit-group exponent at all 2-power moduli with exponent at
    least three: exactly 2^(k−2). The lower bound is witnessed by 5. -/
theorem groupCarmichael_two_power (j : ℕ) :
    groupCarmichael (2^(j+3))=2^(j+1) := by
  let L : ℕ := 2^(j+3)
  letI : NeZero L := ⟨by exact pow_ne_zero _ (by decide : (2:ℕ)≠0)⟩
  have upper : groupCarmichael L ∣ 2^(j+1) := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    let t : ℕ := (u : ZMod L).val
    have hcop : t.Coprime L := ZMod.val_coe_unit_coprime u
    have hd : 2∣L := by change 2^1∣2^(j+3); exact pow_dvd_pow _ (by omega)
    have ht : ¬2∣t := (Nat.prime_two.coprime_iff_not_dvd).mp (hcop.coprime_dvd_right hd).symm
    have H : t^(2^(j+1)) ≡ 1 [MOD L] := odd_two_power_upper t j ht
    have HE := (ZMod.eq_iff_modEq_nat L).mpr H
    have hT : (t : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val _
    apply Units.ext
    simpa only [Nat.cast_pow,Nat.cast_one,hT,Units.val_pow_eq_pow_val,Units.val_one] using HE
  obtain ⟨e,he,hExp⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp upper
  change groupCarmichael L=2^(j+1)
  rw [hExp]
  congr 1
  by_contra h
  have he' : e≤j := by omega
  have h5 : Nat.Coprime 5 L := Nat.prime_two.coprime_pow_of_not_dvd (by decide)
  let u := ZMod.unitOfCoprime 5 h5
  have H : u^(2^e)=1 := by
    rw [← hExp]
    exact Monoid.pow_exponent_eq_one _
  have HH := congrArg (fun x : (ZMod L)ˣ => (x : ZMod L)) H
  simp only [Units.val_pow_eq_pow_val,Units.val_one,u,ZMod.coe_unitOfCoprime] at HH
  have hm : 5^(2^e) ≡ 1 [MOD L] :=
    (ZMod.eq_iff_modEq_nat L).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using HH)
  have Hd : 2^(e+3)∣L := pow_dvd_pow _ (by omega)
  exact (five_two_power_not_dvd e) (Nat.ModEq.of_dvd Hd hm)

#print axioms groupCarmichael_two_power
end
end Pratt
