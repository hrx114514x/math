import Suite.RankV10ZeroComponentProjectionRank

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2100000

/-- Projection rank at most one kills actual 2×2 cross inner-product
determinants, with arbitrary unnormalized vectors in either space. -/
theorem rank_one_orthogonal_cross_projection_determinant_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E)
    (h : Module.finrank ℂ (LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype)) ≤ 1)
    (u v : L) (x y : K) :
    inner (𝕜 := ℂ) (u:E) (x:E) * inner (𝕜 := ℂ) (v:E) (y:E) =
    inner (𝕜 := ℂ) (u:E) (y:E) * inner (𝕜 := ℂ) (v:E) (x:E) := by
  classical
  let P : L →ₗ[ℂ] K := K.orthogonalProjection.toLinearMap.comp L.subtype
  have hp (a : L) (b : K) :
      inner (𝕜 := ℂ) (a:E) (b:E) = inner (𝕜 := ℂ) (P a) b := by
    have H := K.orthogonalProjection_inner_eq_zero (a:E) (b:E) b.2
    rw [inner_sub_left] at H
    exact sub_eq_zero.mp H
  rw [hp,hp,hp,hp]
  by_cases hu : P u = 0
  · simp [hu]
  · have h₀ : (Submodule.span ℂ {P u} : Submodule ℂ K) ≤ LinearMap.range P :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨u,rfl⟩
    have h₁ : Module.finrank ℂ (Submodule.span ℂ {P u}) = 1 := finrank_span_singleton hu
    have he : Submodule.span ℂ {P u} = LinearMap.range P := Submodule.eq_of_le_of_finrank_eq h₀
      (le_antisymm (Submodule.finrank_mono h₀) (h₁ ▸ h))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show P v ∈ Submodule.span ℂ {P u} from he.symm ▸ ⟨v,rfl⟩)
    rw [← hc,inner_smul_left,inner_smul_left]
    ring

#print axioms rank_one_orthogonal_cross_projection_determinant_zero
end PPTRank
