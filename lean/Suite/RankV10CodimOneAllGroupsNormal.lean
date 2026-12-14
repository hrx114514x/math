import Suite.RankV10OneResidualExcludesNonnormalGroups

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder
set_option maxHeartbeats 2200000

/-- A genuinely one-row extension of an exact-rank old block with at
least two normalized nonzero first-functional groups cannot have any
nonnormal projected block when it has no rank-one second slices. -/
theorem codim_one_no_rank_one_forces_all_normal
    {I A B E E' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) (h : A)
    (split : ∀ a : A, ∃ u : U, ∃ t : ℂ, a=(u:A)+t•h)
    (n : I→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)] [∀ i,Nonempty (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i) →ₗ[ℂ] B) (hEmb : ∀ i,Function.Injective (emb i))
    (J : ∀ i,EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E)
    (l : I→U→ₗ[ℂ] ℂ) (u₀ : I→U) (unit : ∀ i,l i (u₀ i)=1)
    (D : B→ₗ[ℂ] E) (Dp : B→ₗ[ℂ] E') (r : B→ₗ[ℂ] ℂ) (w : E)
    (M : ∀ i,Matrix (n i) (n i) ℂ)
    (positive : ∀ b,0≤signedBlockNorm D Dp b+‖r b‖^2)
    (block : ∀ i (x : EuclideanSpace ℂ (n i)),
      signedBlockNorm D Dp (emb i x)=
        ‖Matrix.toEuclideanLin (M i) x‖^2-‖Matrix.toEuclideanLin (M i)ᴴ x‖^2)
    (orth : ∀ i j,i≠j→∀ (x : EuclideanSpace ℂ (n i)) (y : EuclideanSpace ℂ (n j)),
      ⟪D (emb j y),D (emb i x)⟫_ℂ=0 ∧ ⟪Dp (emb j y),Dp (emb i x)⟫_ℂ=0)
    (old : ∀ i (u : U) y,C u (emb i y)=l i u • J i y)
    (new : ∀ i y,C h (emb i y)=J i (Matrix.toEuclideanLin (M i) y)+r (emb i y) • w)
    (spread : ∀ i : I,∃ j : I,i≠j)
    (noOne : ∀ b : B,b≠0→Module.finrank ℂ (LinearMap.range (C.flip b))≠1) :
    ∀ i,(M i)ᴴ*M i=M i*(M i)ᴴ := by
  intro i
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,hij⟩ := spread i
  have hrest := one_residual_nonnormal_group_forces_other_groups_normal
    n emb D Dp r M positive block orth i bad j hij
  letI : Nontrivial (EuclideanSpace ℂ (n j)) :=
    (WithLp.equiv 2 (n j→ℂ)).symm.nontrivial
  have gone (y : EuclideanSpace ℂ (n j)) :
      C h (emb j y)=J j (Matrix.toEuclideanLin (M j) y) := by
    rw [new,hrest.2,zero_smul,add_zero]
  obtain ⟨b,hb,hRank⟩ := zero_scalar_residual_on_group_produces_rank_one_slice
    C U h split (emb j) (hEmb j) (J j) (l j) (u₀ j) (unit j)
    (Matrix.toEuclideanLin (M j)) (old j) gone
  exact noOne b hb hRank

end PPTRank

#print axioms PPTRank.codim_one_no_rank_one_forces_all_normal
