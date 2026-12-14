import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic

namespace Pratt
noncomputable section

/-- The actual Carmichael function as a unit-group exponent; unrelated to
    the finite audit's arithmetic formula until prime powers are identified. -/
def groupCarmichael (n : ℕ) : ℕ := Monoid.exponent (ZMod n)ˣ

/-- The manuscript's exact lcm rule, without a coprimality assumption.
    This is for the actual exponent of the unit group. -/
theorem groupCarmichael_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    groupCarmichael (Nat.lcm a b) = Nat.lcm (groupCarmichael a) (groupCarmichael b) := by
  let L := Nat.lcm a b
  let D := Nat.lcm (groupCarmichael a) (groupCarmichael b)
  letI : NeZero L := ⟨Nat.lcm_ne_zero ha hb⟩
  have haL : a ∣ L := Nat.dvd_lcm_left a b
  have hbL : b ∣ L := Nat.dvd_lcm_right a b
  have hAD : groupCarmichael a ∣ D := Nat.dvd_lcm_left _ _
  have hBD : groupCarmichael b ∣ D := Nat.dvd_lcm_right _ _
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    let t := (u : ZMod L).val
    have hu : (t : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val _
    have H (m : ℕ) (hm : m ∣ L) (hD : groupCarmichael m ∣ D) : t^D ≡ 1 [MOD m] := by
      let z := ZMod.unitsMap hm u
      change Monoid.exponent (ZMod m)ˣ ∣ D at hD
      have hp : z ^ D = 1 := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hD) z
      have hcast : (z : ZMod m) = (t : ZMod m) := by
        simp only [z,ZMod.unitsMap_val,← hu]
        exact ZMod.cast_natCast hm t
      have H := congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) hp
      simp only [Units.val_pow_eq_pow_val,Units.val_one,hcast] at H
      exact (ZMod.eq_iff_modEq_nat m).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using H)
    have hL : t^D ≡ 1 [MOD L] := Nat.mod_lcm (H a haL hAD) (H b hbL hBD)
    apply Units.ext
    have H := (ZMod.eq_iff_modEq_nat L).mpr hL
    simpa only [Nat.cast_pow,Nat.cast_one,hu,Units.val_pow_eq_pow_val,Units.val_one] using H
  · exact Nat.lcm_dvd (MonoidHom.exponent_dvd (ZMod.unitsMap_surjective haL))
      (MonoidHom.exponent_dvd (ZMod.unitsMap_surjective hbL))

/-- Iterating the true Carmichael function commutes with lcm, provided
    both input orbits remain positive; positivity follows for unit-group
    exponents of positive moduli. -/
theorem groupCarmichael_pos {n : ℕ} (hn : 0 < n) : 0 < groupCarmichael n := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

theorem groupCarmichael_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < (groupCarmichael^[k]) n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact groupCarmichael_pos ih

theorem groupCarmichael_iterate_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (groupCarmichael^[k]) (Nat.lcm a b) =
      Nat.lcm ((groupCarmichael^[k]) a) ((groupCarmichael^[k]) b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih,groupCarmichael_lcm (groupCarmichael_iterate_pos ha k).ne'
      (groupCarmichael_iterate_pos hb k).ne']

#print axioms groupCarmichael_lcm
#print axioms groupCarmichael_iterate_lcm
end
end Pratt
