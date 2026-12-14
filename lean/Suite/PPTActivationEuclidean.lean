import Suite.PPTActivationExclusion
import Suite.PPTActivationEffects
import Mathlib.Analysis.CStarAlgebra.Matrix

open scoped Matrix Matrix.L2OpNorm ComplexOrder InnerProductSpace BigOperators
namespace PPTActivationEuclidean

open PPTActivationOperator PPTActivationExclusion
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

private theorem pos_matrix (M : Matrix A A ℂ)
    (h : Pos ((Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)) M)) : M.PosSemidef := by
  let φ := Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)
  have hself : M.IsHermitian := by
    change star M = M
    apply φ.injective
    change φ (star M) = φ M
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    exact h.1
  refine ⟨hself, fun x => ?_⟩
  let v : EuclideanSpace ℂ A := (WithLp.equiv _ _).symm x
  have hexp : @inner ℂ _ _ v (φ M v) = dotProduct (star x) (M.mulVec x) := by
    simp only [v, φ, Matrix.toEuclideanCLM_piLp_equiv_symm,
      EuclideanSpace.inner_piLp_equiv_symm, Matrix.toLin'_apply]
    rw [dotProduct_comm]
  have hconj := inner_conj_symm (𝕜:=ℂ) (φ M v) v
  have hsym : @inner ℂ _ _ (φ M v) v = @inner ℂ _ _ v (φ M v) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, h.1]
  rw [hsym] at hconj
  rw [← hexp,RCLike.nonneg_iff]
  refine ⟨h.2 v,?_⟩
  change (@inner ℂ _ _ v (φ M v)).im = 0
  have hi := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- The explicit operator criterion transported to the actual finite
complex matrices and the manuscript's positive-semidefinite POVM definition. -/
theorem matrix_explicit_exclusion (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (Q : I → Matrix A A ℂ) (hQ : ∀ i, PPTActivationEffects.OrthogonalProjection (Q i))
    (hsmall : ‖∑ i, (p i:ℂ) • Q i‖ < 1/6) :
    ∃ E, PPTActivationEffects.IsExclusion Q E := by
  classical
  let φ := Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)
  let P := fun i => φ (Q i)
  have hP (i : I) : (P i).adjoint = P i := by
    change star (φ (Q i)) = φ (Q i)
    rw [← map_star]
    exact congrArg φ (hQ i).1.eq
  have hPP (i : I) : P i * P i = P i := by
    simp [P, ← map_mul, (hQ i).2]
  have hs : ‖mean p P‖ < 1/6 := by
    rw [Matrix.cstar_norm_def] at hsmall
    simpa only [P, φ, mean, map_sum, map_smul] using hsmall
  obtain ⟨F,hpos,ht,hzero⟩ := explicit_exclusion p hp hsum P hP hPP hs
  let E := fun i => φ.symm (F i)
  have he (i : I) : φ (E i) = F i := φ.apply_symm_apply _
  have heRing (i : I) : φ.toRingEquiv (E i) = F i := he i
  refine ⟨E,fun i => ?_,?_,fun i => ?_⟩
  · apply pos_matrix
    change Pos (φ (E i))
    rw [he]
    exact hpos i
  · apply φ.injective
    simpa only [map_sum,map_one,he,heRing] using ht
  · apply φ.injective
    simpa only [map_mul,map_zero,he,heRing,P] using hzero i

#print axioms matrix_explicit_exclusion
end PPTActivationEuclidean
