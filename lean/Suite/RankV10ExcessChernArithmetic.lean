import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain

open scoped Polynomial
namespace PPTRank

/-- Algebraic evaluation of the clean-component excess formula. This
identifies the coefficient after the normal-bundle quotient, but does
not assume or formalize the geometric excess-intersection theorem. -/
theorem excess_chern_component_polynomial_coeff
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (P : ℤ[X]) (hP : (1 + Polynomial.X)^(n-k) * P = (1+Polynomial.X)^(n+1)) :
    P.coeff (k-1) = ((k+1).choose 2 : ℤ) := by
  have hne : (1+(Polynomial.X : ℤ[X])) ≠ 0 := by
    intro hh
    have he := congrArg (fun p : ℤ[X] => p.coeff 1) hh
    simp [Polynomial.coeff_add,Polynomial.coeff_one] at he
  have he : P = (1+Polynomial.X)^(k+1) := by
    apply mul_left_cancel₀ (pow_ne_zero (n-k) hne)
    rw [hP,←pow_add]
    congr 1
    omega
  rw [he,Polynomial.coeff_one_add_X_pow]
  congr 1
  exact Nat.choose_symm_of_eq_add (show k+1 = (k-1)+2 by omega)

/-- Top Chern coefficient for n+1 rows of O(1,1) on P² × Pⁿ⁻¹,
expressed by marking the first factor with one formal variable. -/
theorem top_chern_product_space_coefficient (n : ℕ) :
    ((1+(Polynomial.X : ℤ[X]))^(n+1)).coeff 2 = ((n+1).choose 2 : ℤ) :=
  Polynomial.coeff_one_add_X_pow ℤ _ _

#print axioms excess_chern_component_polynomial_coeff
#print axioms top_chern_product_space_coefficient
end PPTRank
