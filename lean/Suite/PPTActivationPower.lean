import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace PPTActivationPower

/-- Ordered multiplication of a finite word, even for noncommuting factors. -/
def wordProduct {S : Type*} [Monoid S] : (n : ℕ) → (Fin n → S) → S
  | 0, _ => 1
  | n+1, a => a 0 * wordProduct n (fun i => a i.succ)

theorem sum_wordProduct {U S : Type*} [Fintype U] [Semiring S] (P : U → S) (r : ℕ) :
    (∑ u : Fin r → U, wordProduct r (P ∘ u)) = (∑ u : U, P u)^r := by
  classical
  induction r with
  | zero => simp [wordProduct]
  | succ r ih =>
    calc
      _ = ∑ u : U × (Fin r → U), P u.1 * wordProduct r (P ∘ u.2) := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r+1) => U)).symm _ _ ?_
        intro u
        rfl
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

#print axioms sum_wordProduct
end PPTActivationPower
