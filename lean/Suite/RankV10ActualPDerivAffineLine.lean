import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace PPTRank
open scoped BigOperators
open MvPolynomial

section
variable {ι : Type*} [Fintype ι]

noncomputable def polynomialDirectionalDiff (p : MvPolynomial ι ℂ) (a δ : ι → ℂ) : ℂ :=
  ∑ i, δ i * eval a (pderiv i p)

theorem polynomial_directional_diff_on_actual_line
    (p : MvPolynomial ι ℂ) (a δ : ι → ℂ) :
    HasDerivAt (fun t : ℂ => eval (fun i => a i + t * δ i) p)
      (polynomialDirectionalDiff p a δ) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [polynomialDirectionalDiff] using (hasDerivAt_const (0:ℂ) c)
  | add p q hp hq =>
    simpa only [polynomialDirectionalDiff,map_add,eval_add,mul_add,Finset.sum_add_distrib] using hp.add hq
  | mul_X p j hp =>
    have line : HasDerivAt (fun t : ℂ => a j+t*δ j) (δ j) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).mul_const (δ j)).const_add (a j)
    have comb := hp.mul line
    have sums : polynomialDirectionalDiff (p*X j) a δ =
        polynomialDirectionalDiff p a δ * a j+eval a p*δ j := by
      unfold polynomialDirectionalDiff
      simp only [pderiv_mul,eval_add,eval_mul,eval_X,mul_add,Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_mul,mul_assoc]
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij
          rw [pderiv_X_of_ne (Ne.symm hij),map_zero,mul_zero,mul_zero]
        · simp
    simpa only [sums,eval_mul,eval_X,zero_mul,add_zero] using comb

end
end PPTRank

#print axioms PPTRank.polynomial_directional_diff_on_actual_line
