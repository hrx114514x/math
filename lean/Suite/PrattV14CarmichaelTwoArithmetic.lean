import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Pratt
set_option maxHeartbeats 500000

/-- Every odd integer reaches 1 after the indicated powering modulo 2^(j+3). -/
theorem odd_two_power_upper (a j : ℕ) (ha : ¬2∣a) :
    a^(2^(j+1)) ≡ 1 [MOD 2^(j+3)] := by
  have aux (j : ℕ) : ∃ c : ℕ, a^(2^(j+1)) = 1+2^(j+3)*c := by
    induction j with
    | zero =>
      have hR : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by
        have H := Nat.mod_lt a (show 0<8 by decide)
        have H' : a%2=1 := by
          have H0 : a%2 ≠ 0 := fun H0 => ha (Nat.dvd_of_mod_eq_zero H0)
          omega
        have HH : (a%8)%2 = a%2 := Nat.mod_mod_of_dvd a (by decide : 2∣8)
        omega
      have hC : (a%8)^2 ≡ 1 [MOD 8] := by
        rcases hR with H|H|H|H <;> rw [H] <;> decide
      have HH : a^2 ≡ 1 [MOD 8] := ((Nat.mod_modEq a 8).symm.pow 2).trans hC
      have ha' : 1 ≤ a^2 := by
        have hn : 0<a := by
          by_contra! H; have h0 : a=0 := by omega
          exact ha (h0 ▸ dvd_zero 2)
        exact Nat.one_le_pow _ _ hn
      obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' ha').mp HH.symm
      refine ⟨c,?_⟩
      change a^2=1+8*c
      omega
    | succ j ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c+2^(j+2)*c^2,?_⟩
      rw [show 2^(j+1+1) = 2^(j+1)*2 by rw [pow_succ],pow_mul,hc]
      simp only [Nat.succ_eq_add_one,show j+1+3=j+3+1 by omega,pow_succ' 2 (j+3),show j+3=j+2+1 by omega,pow_succ' 2 (j+2)]
      ring
  obtain ⟨c,hc⟩ := aux j
  rw [hc]
  exact (Nat.modEq_iff_dvd' (show 1≤1+2^(j+3)*c by omega)).mpr
    (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _) |>.symm

/-- An odd quotient after removing the exact leading power of 2 for
    the element 5. This is the lower-bound witness for the true unit
    exponent, not a bound inferred from numerical tests. -/
theorem five_two_power_exact (j : ℕ) :
    ∃ c : ℕ, 5^(2^j) = 1+2^(j+2)*(2*c+1) := by
  induction j with
  | zero => exact ⟨0,by norm_num⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c+2^j*(2*c+1)^2,?_⟩
    rw [pow_succ 2 j,pow_mul,hc]
    simp only [Nat.succ_eq_add_one,show j+1+2=j+2+1 by omega,pow_succ' 2 (j+2)]
    rw [show j+2=j+1+1 by omega,pow_succ' 2 (j+1),pow_succ' 2 j]
    ring

theorem five_two_power_not_dvd (j : ℕ) :
    ¬5^(2^j) ≡ 1 [MOD 2^(j+3)] := by
  obtain ⟨c,hc⟩ := five_two_power_exact j
  rw [hc]
  intro H
  have HD := (Nat.modEq_iff_dvd' (show 1 ≤ 1+2^(j+2)*(2*c+1) by omega)).mp H.symm
  rw [Nat.add_sub_cancel_left,show j+3=j+2+1 by omega,pow_succ' 2 (j+2)] at HD
  rw [mul_comm 2] at HD
  have HP : 0 < 2^(j+2) := by positivity
  have H2 : 2∣2*c+1 := Nat.dvd_of_mul_dvd_mul_left HP HD
  omega

#print axioms odd_two_power_upper
#print axioms five_two_power_not_dvd
end Pratt
