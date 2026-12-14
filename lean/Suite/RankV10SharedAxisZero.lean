import Suite.RankV10ExteriorActualAngleSum

namespace PPTRank
open scoped InnerProductSpace BigOperators

/-- If two different occupied projection directions are at most
one-dimensional, any axis shared by their source subspaces is
annihilated by the common target projection. -/
theorem shared_axis_projects_to_zero_off_common_direction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L M K : Submodule ℂ E) (e : E) (hL : e∈L) (hM : e∈M)
    (ha1 : Module.finrank ℂ (LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype)) ≤ 1)
    (hb1 : Module.finrank ℂ (LinearMap.range (K.orthogonalProjection.toLinearMap.comp M.subtype)) ≤ 1)
    (hd : LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype)≠
      LinearMap.range (K.orthogonalProjection.toLinearMap.comp M.subtype)) :
    K.orthogonalProjection e=0 := by
  by_contra he
  let A := LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype)
  let B := LinearMap.range (K.orthogonalProjection.toLinearMap.comp M.subtype)
  let x := K.orthogonalProjection e
  have hxa : x∈A := ⟨⟨e,hL⟩,rfl⟩
  have hxb : x∈B := ⟨⟨e,hM⟩,rfl⟩
  have ha : Submodule.span ℂ {x} ≤ A := (Submodule.span_singleton_le_iff_mem x A).mpr hxa
  have hb : Submodule.span ℂ {x} ≤ B := (Submodule.span_singleton_le_iff_mem x B).mpr hxb
  have hOne : Module.finrank ℂ (Submodule.span ℂ {x})=1 := finrank_span_singleton he
  have hA : Submodule.span ℂ {x}=A := Submodule.eq_of_le_of_finrank_le ha (by rwa [hOne])
  have hB : Submodule.span ℂ {x}=B := Submodule.eq_of_le_of_finrank_le hb (by rwa [hOne])
  exact hd (hA.symm.trans hB)

#print axioms shared_axis_projects_to_zero_off_common_direction
end PPTRank
