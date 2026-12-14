import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Logic.Equiv.Option

namespace PPTRank
open MvPolynomial

theorem option_pderiv_is_univariate_derivative {σ : Type*} (p : MvPolynomial (Option σ) ℂ) :
    optionEquivLeft ℂ σ (pderiv none p) = Polynomial.derivative (optionEquivLeft ℂ σ p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p a hp =>
    cases a with
    | none =>
      simp [pderiv_mul,map_add,map_mul,optionEquivLeft_X_none,Polynomial.derivative_mul,hp] <;> ring
    | some a =>
      simp [pderiv_mul,map_add,map_mul,optionEquivLeft_X_some,Polynomial.derivative_mul,hp] <;> ring

/-- In characteristic zero a nonconstant prime divisor cannot divide
all its partial derivatives. Choose a variable of positive degree and
use the actual univariate derivative over the remaining variables. -/
theorem complex_prime_divisor_has_gradient_not_divisible {σ : Type*} (p : MvPolynomial σ ℂ)
    (pr : Prime p) : ∃ j, ¬p ∣ pderiv j p := by
  classical
  have variable_exists : ∃ j, 0 < p.degreeOf j := by
    by_contra! H
    have eq : p = C (p.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · subst m
        rfl
      · apply by_contradiction
        intro hc
        have hm' : m ∈ p.support := mem_support_iff.mpr hc
        apply hm
        ext i
        have hi := (degreeOf_le_iff.mp (H i)) _ hm'
        exact (Nat.eq_zero_of_le_zero hi).symm
    have nz : p.coeff 0 ≠ 0 := by
      intro z
      have h := eq
      rw [z,map_zero] at h
      exact pr.ne_zero h
    exact pr.not_unit (eq ▸ (isUnit_iff_ne_zero.mpr nz).map (C : ℂ →+* MvPolynomial σ ℂ))
  obtain ⟨j,hj⟩ := variable_exists
  let S := {i : σ // i ≠ j}
  let f : σ ≃ Option S := (Equiv.optionSubtypeNe j).symm
  let P := rename f p
  let g := optionEquivLeft ℂ S
  have fj : f j = none := Equiv.optionSubtypeNe_symm_self j
  have deg : 0 < (g P).natDegree := by
    change 0 < (optionEquivLeft ℂ S (rename f p)).natDegree
    rw [natDegree_optionEquivLeft,←fj,degreeOf_rename_of_injective f.injective]
    exact hj
  have hder : g (rename f (pderiv j p)) = (g P).derivative := by
    rw [←pderiv_rename f.injective j p,fj]
    exact option_pderiv_is_univariate_derivative P
  refine ⟨j,?_⟩
  rintro ⟨q,hq⟩
  have dv : g P ∣ (g P).derivative := by
    refine ⟨g (rename f q),?_⟩
    rw [←hder,hq,map_mul,map_mul]
  have N : (g P).derivative ≠ 0 := fun h => (Nat.ne_of_gt deg)
    (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  exact (not_le_of_gt (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt deg)))
    (Polynomial.natDegree_le_of_dvd dv N)

end PPTRank

#print axioms PPTRank.complex_prime_divisor_has_gradient_not_divisible
