import Suite.RankV10NormalRow
import Suite.RankV10ElementaryNegative

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1200000

theorem euclidean_matrix_composition_apply
    {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (A*B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  apply (WithLp.equiv 2 (n → ℂ)).injective
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply,Matrix.mulVec_mulVec]

/-- The actual squared norm difference between an external projected
block and its primed adjoint is exactly the self-commutator quadratic
form, with the manuscript's sign and complex orientation. -/
theorem projected_adjoint_norm_diff_eq_commutator
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin M x‖^2 - ‖Matrix.toEuclideanLin Mᴴ x‖^2 =
      (star ((WithLp.equiv 2 (n → ℂ)) x) ⬝ᵥ
        ((Mᴴ*M - M*Mᴴ) *ᵥ ((WithLp.equiv 2 (n → ℂ)) x))).re := by
  have he (A : Matrix n n ℂ) :
      ⟪x,Matrix.toEuclideanLin (Aᴴ*A) x⟫_ℂ =
        ⟪Matrix.toEuclideanLin A x,Matrix.toEuclideanLin A x⟫_ℂ := by
    rw [euclidean_matrix_composition_apply, external_matrix_adjoint_action_inner,
      Matrix.conjTranspose_conjTranspose]
  have hd := he M
  have hdp := he Mᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hdp
  have hQ : ⟪x,Matrix.toEuclideanLin (Mᴴ*M - M*Mᴴ) x⟫_ℂ =
      ⟪Matrix.toEuclideanLin M x,Matrix.toEuclideanLin M x⟫_ℂ -
        ⟪Matrix.toEuclideanLin Mᴴ x,Matrix.toEuclideanLin Mᴴ x⟫_ℂ := by
    rw [map_sub,LinearMap.sub_apply,inner_sub_right,hd,hdp]
  have hr := congrArg Complex.re hQ
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hr
  simp only [EuclideanSpace.inner_eq_star_dotProduct,Matrix.piLp_equiv_toEuclideanLin_apply,
    Complex.sub_re,dotProduct_comm] at hr
  let y := (WithLp.equiv 2 (n → ℂ)) x
  change ((((Mᴴ*M - M*Mᴴ) *ᵥ y) ⬝ᵥ star y).re) =
    ((‖Matrix.toEuclideanLin M x‖ : ℂ)^2).re -
      ((‖Matrix.toEuclideanLin Mᴴ x‖ : ℂ)^2).re at hr
  have hpow (z : ℝ) : ((z : ℂ)^2).re = z^2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hpow,hpow] at hr
  change _ = (star y ⬝ᵥ ((Mᴴ*M - M*Mᴴ) *ᵥ y)).re
  rw [dotProduct_comm]
  exact hr.symm

/-- A projected block and its adjoint cannot have a genuinely one-sided
norm inequality unless the matrix is normal. Uses the explicit
negative commutator direction, with no spectral approximation. -/
theorem normal_of_nonnegative_projected_norm_difference
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ)
    (h : ∀ x : EuclideanSpace ℂ n,
      0 ≤ ‖Matrix.toEuclideanLin M x‖^2 - ‖Matrix.toEuclideanLin Mᴴ x‖^2) :
    Mᴴ*M = M*Mᴴ := by
  by_contra hn
  obtain ⟨x,hx⟩ := nonnormal_negative_matrix_test M hn
  have hx' := h ((WithLp.equiv 2 (n → ℂ)).symm x)
  rw [projected_adjoint_norm_diff_eq_commutator,Equiv.apply_symm_apply] at hx'
  exact not_lt_of_ge hx' hx

#print axioms projected_adjoint_norm_diff_eq_commutator
#print axioms normal_of_nonnegative_projected_norm_difference
end PPTRank
