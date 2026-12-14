import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace PPTRank

private theorem choose4_product (x : ℕ) :
    24 * ((x + 5).choose 4) = (x+2)*(x+3)*(x+4)*(x+5) := by
  have c1 := Nat.succ_mul_choose_eq (x+1) 0
  have c2 := Nat.succ_mul_choose_eq (x+2) 1
  have c3 := Nat.succ_mul_choose_eq (x+3) 2
  have c4 := Nat.succ_mul_choose_eq (x+4) 3
  simp only [Nat.succ_eq_add_one, Nat.choose_zero_right, Nat.mul_one] at c1 c2 c3 c4
  have t1 : (x+2).choose 1 = x+2 := by simpa using c1.symm
  have t2 : (x+3).choose 2 * 2 = (x+3) * (x+2).choose 1 := by convert c2.symm using 1 <;> congr 1 <;> omega
  have t3 : (x+4).choose 3 * 3 = (x+4) * (x+3).choose 2 := by convert c3.symm using 1 <;> congr 1 <;> omega
  have t4 : (x+5).choose 4 * 4 = (x+5) * (x+4).choose 3 := by convert c4.symm using 1 <;> congr 1 <;> omega
  calc
    24 * (x+5).choose 4 = 2 * (3 * ((x+5).choose 4 * 4)) := by ring
    _ = (x+5) * (2 * ((x+4).choose 3 * 3)) := by rw [t4]; ring
    _ = (x+5) * ((x+4) * ((x+3).choose 2 * 2)) := by rw [t3]; ring
    _ = _ := by rw [t2, t1]; ring

/-- The final incidence contradiction of exterior.tex, once its two geometric
intersection counts and ordinary incidence inequalities have been obtained.
Natural-number equalities retain the divisibility constraints in small cases. -/
theorem exterior_incidence_impossible (d M N J : ℕ) (hd : 2 ≤ d)
    (hM : 5*M = (3*d+5).choose 4) (hN : 5*N = (d+5).choose 4)
    (hJN : J*N = 3*M) (hJ : 2*N+1 ≤ J) : False := by
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with rfl | rfl | rfl | hd
  · norm_num [Nat.choose] at hM hN
    have hMn : M = 66 := by omega
    have hNn : N = 7 := by omega
    rw [hMn,hNn] at hJN
    omega
  · norm_num [Nat.choose] at hM
    omega
  · norm_num [Nat.choose] at hN
    omega
  · let x : ℤ := (d : ℤ)-5
    have hx : 0 ≤ x := by dsimp [x]; omega
    have dd : (d : ℤ) = x+5 := by dsimp [x]; ring
    have eM := choose4_product (3*d)
    have eN := choose4_product d
    rw [← hM] at eM
    rw [← hN] at eN
    have eMi : 120 * (M : ℤ) = (3*(d : ℤ)+2)*(3*d+3)*(3*d+4)*(3*d+5) := by
      rw [show (120 : ℤ) * M = 24 * (5 * M) by ring]
      exact_mod_cast eM
    have eNi : 120 * (N : ℤ) = ((d : ℤ)+2)*(d+3)*(d+4)*(d+5) := by
      rw [show (120 : ℤ) * N = 24 * (5 * N) by ring]
      exact_mod_cast eN
    have pos : 0 <
        2*((x+7)*(x+8)*(x+9)*(x+10))^2 -
        360*((3*x+17)*(3*x+18)*(3*x+19)*(3*x+20)) := by
      rw [show 2*((x+7)*(x+8)*(x+9)*(x+10))^2 -
        360*((3*x+17)*(3*x+18)*(3*x+19)*(3*x+20)) =
        2*x^8+136*x^7+4036*x^6+68272*x^5+690826*x^4+
        4127896*x^3+13698512*x^2+21413520*x+8942400 by ring]
      positivity
    rw [dd] at eMi eNi
    have eM' : 120 * (M : ℤ) = (3*x+17)*(3*x+18)*(3*x+19)*(3*x+20) := by
      rw [eMi]; ring
    have eN' : 120 * (N : ℤ) = (x+7)*(x+8)*(x+9)*(x+10) := by
      rw [eNi]; ring
    rw [← eM', ← eN'] at pos
    have bound := Nat.mul_le_mul_right N hJ
    rw [hJN] at bound
    have boundi : ((2 : ℤ)*N+1)*N ≤ 3*M := by exact_mod_cast bound
    have nonnegN : 0 ≤ (N : ℤ) := by positivity
    nlinarith only [pos, boundi, nonnegN]

#print axioms exterior_incidence_impossible
end PPTRank
