import Suite.RankV10BinaryPencilCofactors
import Suite.RankV10PencilCoefficientIndependence

open scoped Matrix BigOperators Polynomial
namespace PPTRank
set_option maxHeartbeats 2500000

/-- Full-column-rank homogeneous (k+1) by k binary pencils have
independent signed-maximal-minor coefficient rows. This proves the
primitive-minor recurrence used for a clean local determinant ideal,
now from actual polynomial minors rather than symbolic coefficients. -/
theorem full_rank_binary_pencil_cofactor_coefficients_independent
    {k : ℕ} (U V : Matrix (Fin (k+1)) (Fin k) ℂ)
    (finite : ∀ z : ℂ, ∃ j : Fin (k+1), ((U+z•V).submatrix j.succAbove id).det ≠ 0)
    (infty : ∃ j : Fin (k+1), (V.submatrix j.succAbove id).det ≠ 0) :
    let f := signedTallMaximalMinors (affinePolynomialPencil U V)
    LinearIndependent ℂ (fun i j : Fin (k+1) => (f j).coeff i) := by
  dsimp only
  let A := affinePolynomialPencil U V
  let f := signedTallMaximalMinors A
  obtain ⟨hprim,⟨j,hj⟩,⟨w,hw⟩⟩ := actual_binary_pencil_cofactors_are_primitive U V finite infty
  have hjn : f j ≠ 0 := by
    intro h
    apply hj
    change (f j).coeff 0 = 0
    rw [h,Polynomial.coeff_zero]
  have hminor : (Aᵀ.submatrix id j.succAbove).det ≠ 0 := by
    have hEq : Aᵀ.submatrix id j.succAbove = (A.submatrix j.succAbove id)ᵀ := by
      ext
      rfl
    rw [hEq,Matrix.det_transpose]
    intro he
    apply hjn
    change (-1 : ℂ[X])^(j:ℕ) * (A.submatrix j.succAbove id).det = 0
    rw [he,mul_zero]
  have hA (i : Fin k) (j : Fin (k+1)) : (Aᵀ i j).degree ≤ 1 := by
    apply Polynomial.degree_le_of_natDegree_le
    have h := Polynomial.natDegree_add_le (Polynomial.C (U j i))
      (Polynomial.X * Polynomial.C (V j i))
    have hh := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℂ[X]))
      (q := Polynomial.C (V j i))
    change (Polynomial.C (U j i) + Polynomial.X * Polynomial.C (V j i)).natDegree ≤ 1
    simp only [Polynomial.natDegree_C,Polynomial.natDegree_X,add_zero] at hh
    exact h.trans (max_le_iff.mpr ⟨by simp,hh⟩)
  have hf := signed_tall_maximal_minors_kernel A
  have hpiece : (k:WithBot ℕ) ≤ (f w).degree := Polynomial.le_degree_of_ne_zero hw
  refine minimal_pencil_kernel_coefficients_independent k Aᵀ hA f hf j hj ?_
  intro g hg hgA
  obtain ⟨p,hp⟩ := primitive_full_row_rank_polynomial_kernel_generates Aᵀ j hminor f g hf hgA hjn hprim
  have hp0 : p ≠ 0 := by intro h; apply hg; funext i; rw [hp,h,mul_zero]; rfl
  have hfw : f w ≠ 0 := by
    intro h
    apply hw
    change (f w).coeff k = 0
    rw [h,Polynomial.coeff_zero]
  refine ⟨w,?_⟩
  rw [hp,Polynomial.degree_mul,Polynomial.degree_eq_natDegree hp0]
  exact hpiece.trans (le_add_of_nonneg_right (by exact_mod_cast (Nat.zero_le p.natDegree)))

#print axioms full_rank_binary_pencil_cofactor_coefficients_independent
end PPTRank
