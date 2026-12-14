import Suite.RankV10ActualNeighborAngle
namespace PPTRank
open scoped InnerProductSpace Classical
theorem actual_gram_neighbor_is_symmetric
    {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) : Symmetric (actualGramNeighbor L) := by
  intro x y H
  have ⟨hx,u,hu,v,hv,h⟩ : x≠y ∧ ∃ u∈L x, ∃ v∈L y, ⟪u,v⟫_ℂ≠0 :=
    ⟨H.1,(actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mp H.2⟩
  exact ⟨Ne.symm hx,(actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mpr
    ⟨v,hv,u,hu,fun hz => h (by rw [←inner_conj_symm,hz,map_zero])⟩⟩

theorem actual_gram_non_neighbor_is_orthogonal
    {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (i j : J) (hij : i≠j)
    (h : ¬actualGramNeighbor L i j) : L j≤(L i)ᗮ := by
  intro y hy
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  exact Classical.byContradiction fun hn => h ⟨hij,
    (actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mpr ⟨x,hx,y,hy,hn⟩⟩

theorem actual_gram_orthogonal_input_zero_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E) (h : K≤Lᗮ) (v : E) (hv : v∈L) : K.orthogonalProjection v=0 := by
  apply Submodule.orthogonalProjection_eq_zero_iff.mpr
  exact (Submodule.mem_orthogonal' _ _).mpr fun u hu => (Submodule.mem_orthogonal _ _).mp (h hu) v hv

theorem actual_gram_non_neighbor_zero_projection
    {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (i j : J) (hij : i≠j)
    (h : ¬actualGramNeighbor L i j) (v : E) (hv : v∈L i) : (L j).orthogonalProjection v=0 :=
  actual_gram_orthogonal_input_zero_projection _ _ (actual_gram_non_neighbor_is_orthogonal L i j hij h) v hv
#print axioms actual_gram_neighbor_is_symmetric
#print axioms actual_gram_non_neighbor_is_orthogonal
#print axioms actual_gram_orthogonal_input_zero_projection
#print axioms actual_gram_non_neighbor_zero_projection
end PPTRank
