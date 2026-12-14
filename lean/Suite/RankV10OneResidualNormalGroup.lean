import Suite.RankV10OneResidualAcrossOrthogonalBlocks
import Suite.RankV10OperatorQuadratic

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder
set_option maxHeartbeats 2000000

/-- A single negative commutator consumes the available scalar
coordinate. Every other actual orthogonal group is normal and sees
strictly zero unprimed residual. -/
theorem one_residual_nonnormal_group_forces_other_groups_normal
    {I B E E' : Type*} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (n : I→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (D : B→ₗ[ℂ] E) (Dp : B→ₗ[ℂ] E') (r : B→ₗ[ℂ] ℂ)
    (A : ∀ i, Matrix (n i) (n i) ℂ)
    (positive : ∀ b,0≤signedBlockNorm D Dp b+‖r b‖^2)
    (block : ∀ i (x : EuclideanSpace ℂ (n i)),
      signedBlockNorm D Dp (emb i x) =
        ‖Matrix.toEuclideanLin (A i) x‖^2-‖Matrix.toEuclideanLin (A i)ᴴ x‖^2)
    (orth : ∀ i j, i≠j → ∀ (x : EuclideanSpace ℂ (n i)) (y : EuclideanSpace ℂ (n j)),
      ⟪D (emb j y), D (emb i x)⟫_ℂ=0 ∧ ⟪Dp (emb j y),Dp (emb i x)⟫_ℂ=0)
    (i : I) (hi : (A i)ᴴ*A i ≠ A i*(A i)ᴴ) :
    ∀ j, i≠j → (A j)ᴴ*A j=A j*(A j)ᴴ ∧ ∀ y,r (emb j y)=0 := by
  classical
  obtain ⟨v,hv⟩ := nonnormal_negative_matrix_test (A i) hi
  let x := (WithLp.equiv 2 (n i→ℂ)).symm v
  have hi' : signedBlockNorm D Dp (emb i x)<0 := by
    rw [block,projected_adjoint_norm_diff_eq_commutator]
    simpa [x] using hv
  intro j hij
  have hy (y : EuclideanSpace ℂ (n j)) :=
    one_residual_other_block_nonnegative_zero_forces_residual_zero D Dp r positive hi'
      (orth i j hij x y).1 (orth i j hij x y).2
  have hj : (A j)ᴴ*A j=A j*(A j)ᴴ :=
    normal_of_nonnegative_projected_norm_difference (A j) (fun y => (block j y) ▸ (hy y).1)
  refine ⟨hj,fun y=>(hy y).2 ?_⟩
  rw [block,projected_adjoint_norm_diff_eq_commutator,hj,sub_self]
  simp

end PPTRank

#print axioms PPTRank.one_residual_nonnormal_group_forces_other_groups_normal
