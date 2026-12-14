import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 1100000

/-- Every diagonal coefficient of a finite-coordinate multilinear
Taylor expansion is an explicit multivariate polynomial: expand
each slot in coordinate basis and sum over assignments. This supplies
the algebraic coefficient representation needed before conjugate
radial polarization; it does not assume Taylor coefficients are
already given as polynomials. -/
theorem diagonal_multilinear_coefficient_is_polynomial
    {σ : Type*} [Fintype σ] [DecidableEq σ] (k : ℕ)
    (T : MultilinearMap ℂ (fun _ : Fin k => σ → ℂ) ℂ) :
    ∃ P : MvPolynomial σ ℂ, ∀ x : σ → ℂ,
      MvPolynomial.eval x P = T (fun _ => x) := by
  classical
  let P : MvPolynomial σ ℂ :=
    ∑ a : Fin k → σ,
      MvPolynomial.C (T (fun j => Pi.single (f := fun _ : σ => ℂ) (a j) 1)) *
        ∏ j, MvPolynomial.X (a j)
  refine ⟨P,fun x => ?_⟩
  have hx : (∑ i : σ, x i • Pi.single (f := fun _ : σ => ℂ) i (1:ℂ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,Finset.sum_ite_eq',eq_comm]
  have he :
      T (fun j : Fin k => ∑ i : σ, x i • Pi.single (f := fun _ : σ => ℂ) i (1:ℂ)) =
        ∑ a : Fin k → σ, T (fun j => x (a j) • Pi.single (f := fun _ : σ => ℂ) (a j) (1:ℂ)) :=
    T.map_sum (fun _ i => x i • Pi.single (f := fun _ : σ => ℂ) i 1)
  calc
    MvPolynomial.eval x P = ∑ a : Fin k → σ,
      T (fun j => Pi.single (f := fun _ : σ => ℂ) (a j) 1) * ∏ j, x (a j) := by
      simp [P,map_sum,map_mul,map_prod]
    _ = ∑ a : Fin k → σ, T (fun j => x (a j) • Pi.single (f := fun _ : σ => ℂ) (a j) (1:ℂ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [T.map_smul_univ,smul_eq_mul,mul_comm]
    _ = T (fun _ => x) := by rw [← he,hx]

#print axioms diagonal_multilinear_coefficient_is_polynomial
end PPTRank
