import Suite.RankV10AbstractGramCone
import Suite.RankV10SaturatedInner

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators

theorem actual_gram_quadratic_sum
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : I→E) (x : I → ℂ) :
    star x ⬝ᵥ (actualGramMatrix f *ᵥ x) =
      (‖∑ i,x i • f i‖^2:ℝ) := by
  have he : star x ⬝ᵥ (actualGramMatrix f *ᵥ x) =
      ⟪∑ i, x i • f i, ∑ i, x i • f i⟫_ℂ := by
    simp only [actualGramMatrix, Matrix.mulVec, dotProduct, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, starRingEnd_apply, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,inner_self_eq_norm_sq_to_K]
  exact (map_pow (algebraMap ℝ ℂ) ‖∑ i,x i • f i‖ 2).symm

/-- The actual projected norm comparison on an inner second subspace
is exactly positive semidefiniteness of its finite inner correction. -/
theorem actual_inner_gram_difference_is_PSD
    {I B E E' : Type*} [Fintype I] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (Q : Submodule ℂ B) (e : I→Q) (D : B→ₗ[ℂ] E) (Dp : B→ₗ[ℂ] E')
    (h : ∀ b ∈ Q,0≤‖D b‖^2-‖Dp b‖^2) :
    (actualGramMatrix (fun i => D (e i))-actualGramMatrix (fun i => Dp (e i))).PosSemidef := by
  classical
  refine ⟨(actualGramMatrix_psd _).1.sub (actualGramMatrix_psd _).1,?_⟩
  intro x
  let b : Q := ∑ i, x i • e i
  have he : (b:B)=∑ i,x i • (e i:B) := by
    simp [b]
  rw [Matrix.sub_mulVec,dotProduct_sub,actual_gram_quadratic_sum,actual_gram_quadratic_sum]
  rw [←Complex.ofReal_sub]
  apply Complex.zero_le_real.mpr
  have hh := h (b:B) b.2
  rw [he,map_sum,map_sum] at hh
  simpa only [map_smul] using hh

end PPTRank

#print axioms PPTRank.actual_inner_gram_difference_is_PSD
