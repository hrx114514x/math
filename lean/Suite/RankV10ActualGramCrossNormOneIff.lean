import Suite.RankV10NormOneProjectionCommonAxis
namespace PPTRank
open scoped InnerProductSpace
theorem gram_cross_projection_norm_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E) :
    ‖K.orthogonalProjection.comp L.subtypeL‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖K.orthogonalProjection (x:E)‖≤1*‖x‖
  exact (K.orthogonalProjection.le_opNorm (x:E)).trans
    (mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg _))

theorem gram_cross_projection_norm_one_iff_nonzero_common_axis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E) [Nontrivial L] :
    ‖K.orthogonalProjection.comp L.subtypeL‖=1 ↔ ∃ x∈L, x∈K ∧ x≠0 := by
  constructor
  · intro h
    obtain ⟨x,hx,hk⟩ := norm_one_cross_projection_has_common_unit L K h
    exact ⟨x,x.2,hk,fun h0 => by
      have H : x=0 := Subtype.ext h0
      simpa [H] using hx⟩
  · rintro ⟨x,hL,hK,h0⟩
    apply le_antisymm (gram_cross_projection_norm_le_one _ _)
    let a : L := ⟨x,hL⟩
    have H := (K.orthogonalProjection.comp L.subtypeL).le_opNorm a
    change ‖K.orthogonalProjection x‖ ≤ ‖K.orthogonalProjection.comp L.subtypeL‖*‖x‖ at H
    have he : (K.orthogonalProjection x:E)=x := Submodule.orthogonalProjection_eq_self_iff.mpr hK
    change ‖(K.orthogonalProjection x:E)‖ ≤ _ at H
    rw [he] at H
    have H' : 1*‖x‖ ≤ ‖K.orthogonalProjection.comp L.subtypeL‖*‖x‖ := by simpa using H
    exact le_of_mul_le_mul_right H' (norm_pos_iff.mpr h0)
#print axioms gram_cross_projection_norm_le_one
#print axioms gram_cross_projection_norm_one_iff_nonzero_common_axis
end PPTRank
