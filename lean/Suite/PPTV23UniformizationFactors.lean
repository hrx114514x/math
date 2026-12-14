import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace LeanSuite.PPTSlot

theorem factorial_tail_upper (n h : ℕ) :
    (n+h).factorial≤n.factorial*(n+h)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
    calc
      _ ≤ (n+h+1)*(n.factorial*(n+h)^h) := Nat.mul_le_mul_left _ ih
      _ ≤ (n+h+1)*(n.factorial*(n+h+1)^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring

theorem factorial_tail_lower (n h : ℕ) :
    n.factorial*n^h≤(n+h).factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ = n*(n.factorial*n^h) := by rw [pow_succ]; ring
      _ ≤ (n+h+1)*(n+h).factorial := Nat.mul_le_mul (by omega) ih
      _ = _ := (Nat.factorial_succ (n+h)).symm


/-- Excursion counting after Poisson uniformization: relative to the reference
n! term, the interleaving binomial cancels one full excursion factorial. -/
theorem clock_interleaving_factorial_bound (n k s : ℕ) :
    ((n+k).choose k)*n.factorial*k.factorial*n^(k+s) ≤ (n+2*k+s).factorial := by
  have e : ((n+k).choose k)*n.factorial*k.factorial=(n+k).factorial := by
    have e := Nat.choose_mul_factorial_mul_factorial (show k≤n+k by omega)
    rw [show n+k-k=n by omega] at e
    simpa [mul_assoc,mul_left_comm,mul_comm] using e
  rw [e]
  calc
    _ ≤ (n+k).factorial*(n+k)^(k+s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ ((n+k)+(k+s)).factorial := factorial_tail_lower _ _
    _ = _ := by congr 1; omega

#print axioms factorial_tail_upper
#print axioms clock_interleaving_factorial_bound
end LeanSuite.PPTSlot
