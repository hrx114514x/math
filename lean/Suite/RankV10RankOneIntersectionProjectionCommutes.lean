import Suite.RankV10ExteriorRankOneDeterminant

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2350000

private theorem rank_one_cross_projection_range_is_intersection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E)
    (h : Module.finrank ℂ (LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype)) ≤ 1)
    (x : E) (hx : x ≠ 0) (hL : x ∈ L) (hK : x ∈ K)
    (y : E) (hy : y ∈ L) : (K.orthogonalProjection y : E) ∈ L := by
  let P : L →ₗ[ℂ] K := K.orthogonalProjection.toLinearMap.comp L.subtype
  let z : K := ⟨x,hK⟩
  have hz : z≠0 := fun he => hx (congrArg (fun a : K => (a:E)) he)
  have hP : P ⟨x,hL⟩ = z := by
    change K.orthogonalProjection x = ⟨x,hK⟩
    apply Subtype.ext
    exact (show (K.orthogonalProjection x : E) = x ↔ x ∈ K from Submodule.orthogonalProjection_eq_self_iff).mpr hK
  have hS : Submodule.span ℂ {z} ≤ LinearMap.range P :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨x,hL⟩,hP⟩
  have hd : Module.finrank ℂ (Submodule.span ℂ {z}) = 1 := finrank_span_singleton hz
  have he : Submodule.span ℂ {z} = LinearMap.range P :=
    Submodule.eq_of_le_of_finrank_eq hS (le_antisymm (Submodule.finrank_mono hS) (hd ▸ h))
  have hm : P ⟨y,hy⟩ ∈ Submodule.span ℂ {z} := he.symm ▸ ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  have h' : r • x = (K.orthogonalProjection y : E) :=
    congrArg (fun a : K => (a:E)) hr
  rw [← h']
  exact L.smul_mem _ hL

/-- A nonzero common vector and the two literal cross ranks at most
one imply both compositions are exactly the projection onto the
intersection; in particular the projections commute. -/
theorem rank_one_cross_projections_with_common_axis_commute
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E)
    (hLK : Module.finrank ℂ (LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype)) ≤ 1)
    (hKL : Module.finrank ℂ (LinearMap.range (L.orthogonalProjection.toLinearMap.comp K.subtype)) ≤ 1)
    (x : E) (hx : x ≠ 0) (hL : x ∈ L) (hK : x ∈ K) :
    ∀ y : E,
      (L.orthogonalProjection (K.orthogonalProjection y : E) : E) =
        (K.orthogonalProjection (L.orthogonalProjection y : E) : E) := by
  intro y
  let I := L ⊓ K
  let p : E := K.orthogonalProjection y
  let r : E := L.orthogonalProjection p
  let q : E := L.orthogonalProjection y
  let s : E := K.orthogonalProjection q
  have hr : r ∈ I := ⟨(L.orthogonalProjection p).2,
    rank_one_cross_projection_range_is_intersection K L hKL x hx hK hL p (K.orthogonalProjection y).2⟩
  have hs : s ∈ I := ⟨rank_one_cross_projection_range_is_intersection L K hLK x hx hL hK q
      (L.orthogonalProjection y).2,(K.orthogonalProjection q).2⟩
  have hI_L : I ≤ L := inf_le_left
  have hI_K : I ≤ K := inf_le_right
  have hrOrth : y-r ∈ Iᗮ := by
    rw [show y-r = (y-p)+(p-r) by abel]
    exact Iᗮ.add_mem
      (Submodule.orthogonal_le hI_K (K.sub_orthogonalProjection_mem_orthogonal y))
      (Submodule.orthogonal_le hI_L (L.sub_orthogonalProjection_mem_orthogonal p))
  have hsOrth : y-s ∈ Iᗮ := by
    rw [show y-s = (y-q)+(q-s) by abel]
    exact Iᗮ.add_mem
      (Submodule.orthogonal_le hI_L (L.sub_orthogonalProjection_mem_orthogonal y))
      (Submodule.orthogonal_le hI_K (K.sub_orthogonalProjection_mem_orthogonal q))
  exact (Submodule.eq_orthogonalProjection_of_mem_orthogonal hr hrOrth).symm.trans
    (Submodule.eq_orthogonalProjection_of_mem_orthogonal hs hsOrth)

#print axioms rank_one_cross_projections_with_common_axis_commute
end PPTRank
