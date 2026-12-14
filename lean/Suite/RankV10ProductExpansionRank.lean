import Suite.RankV10InnerGramIncrement

open scoped Matrix InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 1200000

/-- The partial transpose of an actual expansion into finitely many
pure product projectors has rank at most the number of terms. This is
the rank comparison used in the pure-product-expansion branch of
four-core-two.tex; the existence of a short expansion is separate. -/
theorem partial_transpose_rank_le_product_expansion_length
    {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
    (a : K → A → ℂ) (b : K → B → ℂ) :
    Module.finrank ℂ (LinearMap.range
      (partialFirst (∑ k, productRowGram (a k) (b k))).mulVecLin) ≤ Fintype.card K := by
  classical
  let c (i : A × B) : K → ℂ := fun k => star (a k i.1) * b k i.2
  let f (i : A × B) : EuclideanSpace ℂ K := (EuclideanSpace.equiv K ℂ).symm (c i)
  have he : partialFirst (∑ k, productRowGram (a k) (b k)) = actualGramMatrix f := by
    apply Matrix.ext
    intro i j
    change (∑ k, productRowGram (a k) (b k)) (j.1,i.2) (i.1,j.2) = ⟪f i,f j⟫_ℂ
    rw [PiLp.inner_apply]
    simp only [Matrix.sum_apply, productRowGram, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    change star (a k j.1 * b k i.2) * (a k i.1 * b k j.2) =
      (star (a k j.1) * b k j.2) * star (star (a k i.1) * b k i.2)
    rw [star_mul,star_mul,star_star]
    ring
  rw [he,matrix_gram_range_finrank_eq_column_span,← finrank_euclideanSpace (𝕜 := ℂ) (ι := K)]
  exact Submodule.finrank_le _

#print axioms partial_transpose_rank_le_product_expansion_length
end PPTRank
