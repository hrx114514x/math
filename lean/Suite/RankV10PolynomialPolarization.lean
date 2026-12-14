import Suite.RankV10CodimFactor
import Suite.RankV10Injective

open scoped Polynomial
namespace PPTRank
set_option maxHeartbeats 1500000

/-- The conjugate diagonal is algebraically determining for a polynomial
in two independent complex variables. This is a rigorously checked
finite polynomial version of the polarized local chart principle;
it does not claim convergence/identity-theorem results for analytic germs. -/
theorem polynomial_two_variable_conjugate_diagonal
    (P : MvPolynomial Bool ℂ)
    (diagonal : ∀ z : ℂ, MvPolynomial.eval (fun i => if i then z else star z) P = 0) :
    P = 0 := by
  classical
  let point (a b : ℂ) : Bool → ℂ := fun i => if i then a else b
  let line (s t : ℂ) : Bool → ℂ := point (s + Complex.I*t) (s - Complex.I*t)
  have hre (s t : ℝ) : MvPolynomial.eval (line s t) P = 0 := by
    have hstar : star ((s:ℂ) + Complex.I*(t:ℂ)) = (s:ℂ) - Complex.I*(t:ℂ) := by
      simp [star_add, star_mul, Complex.star_def, Complex.conj_I, sub_eq_add_neg, mul_comm]
    simpa only [line,point,hstar] using diagonal ((s:ℂ) + Complex.I*(t:ℂ))
  have hlineT (s t : ℂ) : line s t = point s s + t • point Complex.I (-Complex.I) := by
    funext i
    cases i <;> simp [line,point,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have hlineS (s t : ℂ) : line s t = point (Complex.I*t) (-Complex.I*t) + s • point 1 1 := by
    funext i
    cases i <;> simp [line,point,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have hrealS (s : ℝ) (t : ℂ) : MvPolynomial.eval (line s t) P = 0 := by
    let Q := restrictionToAffineLine (point s s) (point Complex.I (-Complex.I)) P
    have hQ : Q = 0 := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨u,hu⟩ := exists_real_eval_ne_zero Q hn
      exact hu (by rw [show Q.eval (u:ℂ) = MvPolynomial.eval (line s u) P by
        rw [hlineT]; exact eval_restrictionToAffineLine _ _ _ _, hre s u])
    rw [hlineT, ← eval_restrictionToAffineLine]
    change Q.eval t = 0
    rw [hQ, Polynomial.eval_zero]
  have hall (s t : ℂ) : MvPolynomial.eval (line s t) P = 0 := by
    let Q := restrictionToAffineLine (point (Complex.I*t) (-Complex.I*t)) (point 1 1) P
    have hQ : Q = 0 := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨u,hu⟩ := exists_real_eval_ne_zero Q hn
      exact hu (by rw [show Q.eval (u:ℂ) = MvPolynomial.eval (line u t) P by
        rw [hlineS]; exact eval_restrictionToAffineLine _ _ _ _, hrealS u t])
    rw [hlineS, ← eval_restrictionToAffineLine]
    change Q.eval s = 0
    rw [hQ, Polynomial.eval_zero]
  apply MvPolynomial.funext
  intro z
  let s := (z true + z false) / 2
  let t := (-Complex.I) * ((z true - z false) / 2)
  have ht : Complex.I*t = (z true - z false)/2 := by
    rw [show Complex.I*t= (Complex.I * (-Complex.I))*((z true-z false)/2) by
      dsimp only [t]; rw [mul_assoc]]
    simp [Complex.I_mul_I]
  have hz : line s t = z := by
    funext i
    cases i <;> simp only [line,point,if_true,if_false,Bool.false_eq_true,ht,s] <;> ring
  simpa [←hz] using hall s t

#print axioms polynomial_two_variable_conjugate_diagonal
end PPTRank
