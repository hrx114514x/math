import Suite.RankV10ExteriorActualAngleSum
import Suite.RankV10ActualGramCrossNormOneIff
namespace PPTRank
open scoped BigOperators InnerProductSpace Classical
set_option maxHeartbeats 2300000
/-- The actual neighbor label type is selected directly by a nonzero
cross projection (zero weights or zero norms are not inserted as neighbors). -/
def actualGramNeighbor {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : I → Submodule ℂ E) (i j : I) : Prop :=
  i≠j ∧ ‖(L j).orthogonalProjection.comp (L i).subtypeL‖≠0

theorem actual_gram_inner_incidence_iff_nonzero_cross_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E) :
    ‖K.orthogonalProjection.comp L.subtypeL‖≠0 ↔
      ∃ x∈L, ∃ y∈K, ⟪x,y⟫_ℂ≠0 := by
  classical
  constructor
  · intro h
    by_contra H
    apply h
    apply (ContinuousLinearMap.opNorm_zero_iff _).mpr
    apply ContinuousLinearMap.ext
    intro x
    change K.orthogonalProjection (x:E)=0
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    exact Classical.byContradiction (fun hn => H ⟨x,x.2,y,hy,hn⟩)
  · rintro ⟨x,hx,y,hy,H⟩ h
    have hh := DFunLike.congr_fun ((ContinuousLinearMap.opNorm_zero_iff _).mp h) (⟨x,hx⟩:L)
    change K.orthogonalProjection x=0 at hh
    exact H ((Submodule.mem_orthogonal' _ _).mp (Submodule.orthogonalProjection_eq_zero_iff.mp hh) _ hy)

/-- The source trace angle identity restricted to the genuinely nonzero
neighbor labels. Inserting no dummy labels avoids any latent incidence
assumption in the grouped equality propagation. -/
theorem actual_neighbor_cross_angle_total
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype I] [DecidableEq I] (L : I → Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (i : I) :
      (∑ j : {j : I // actualGramNeighbor L i j}, ((Module.finrank ℂ (L j.1):ℝ)-1)*
        ‖(L j.1).orthogonalProjection.comp (L i).subtypeL‖^2) =
      ((Module.finrank ℂ E:ℝ)-(Module.finrank ℂ (L i):ℝ))*(Module.finrank ℂ (L i):ℝ) := by
  classical
  let f (j : I) := ((Module.finrank ℂ (L j):ℝ)-1)*
    ‖(L j).orthogonalProjection.comp (L i).subtypeL‖^2
  have H := gram_subspace_occupied_direction_angle_sum L hCross hCount i
  rw [←Finset.sum_subtype (Finset.univ.filter (actualGramNeighbor L i)) (by simp) f]
  change ∑ j ∈ Finset.univ.filter (actualGramNeighbor L i), f j=_
  rw [←H]
  apply Finset.sum_subset
  · intro j hj
    have h : actualGramNeighbor L i j := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨Ne.symm h.1,Finset.mem_univ _⟩
  · intro j hj hn
    have hj' := Finset.ne_of_mem_erase hj
    have H : ‖(L j).orthogonalProjection.comp (L i).subtypeL‖=0 := by
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hj',hh⟩)
    simp [f,H]
#print axioms actual_gram_inner_incidence_iff_nonzero_cross_projection
#print axioms actual_neighbor_cross_angle_total
end PPTRank
