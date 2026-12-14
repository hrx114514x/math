import Suite.RankV10EveryGoodSliceResidualCancel

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 2500000

/-- A vector paired trivially with every external group is perpendicular
to their actual joint span, not just to the sampled group rows. -/
theorem perpendicular_to_actual_group_span
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ι → Type*} (J : ∀ i,T i→E) (x : E)
    (h : ∀ i y,⟪J i y,x⟫_ℂ=0) :
    x∈(Submodule.span ℂ (⋃ i,Set.range (J i)))ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have le : Submodule.span ℂ (⋃ i,Set.range (J i)) ≤ (ℂ ∙ x)ᗮ := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    obtain ⟨z,rfl⟩ := hi
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hz : ⟪x,J i z⟫_ℂ=0 := inner_eq_zero_symm.mp (h i z)
    rw [inner_smul_left,hz,mul_zero]
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (le hy) x
    (Submodule.subset_span (by simp)))

/-- The actual orthogonal projection onto a split old space is already in
the inner old subspace when the input has no external group coordinate. -/
theorem whole_old_projection_mem_actual_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S I O : Submodule ℂ E) (hs : S=I⊔O) (hio : I≤Oᗮ)
    (x : E) (hx : x∈Oᗮ) :
    S.orthogonalProjectionFn x∈I := by
  have hi : I.orthogonalProjectionFn x∈I := I.orthogonalProjectionFn_mem x
  have w : x-I.orthogonalProjectionFn x∈Sᗮ := by
    rw [hs,←Submodule.inf_orthogonal]
    exact ⟨I.sub_orthogonalProjection_mem_orthogonal x, (Oᗮ).sub_mem hx (hio hi)⟩
  have pe : S.orthogonalProjectionFn x=I.orthogonalProjectionFn x :=
    Submodule.eq_orthogonalProjection_of_mem_orthogonal
      ((show I≤S by rw [hs]; exact le_sup_left) hi) w
  rwa [pe]

/-- Exact range ledger for a group-split second space, from the genuine
old bilinear columns and one normalized old first vector per group. -/
theorem actual_group_split_column_span
    {U B E ι : Type*} [Fintype ι]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module ℂ (T i)]
    (D : U→B→ₗ[ℂ] E) (Q : Submodule ℂ B)
    (emb : ∀ i,T i→ₗ[ℂ] B) (P : ∀ i,B→ₗ[ℂ] T i)
    (J : ∀ i,T i→E) (l : ι→U→ℂ) (u₀ : ι→U)
    (hQ : ∀ b,b-(∑ i,emb i (P i b))∈Q)
    (hD : ∀ u i y,D u (emb i y)=l i u • J i y) (h₀ : ∀ i,l i (u₀ i)=1) :
    Submodule.span ℂ {x | ∃ u b,D u b=x} =
      Submodule.span ℂ {x | ∃ (u : U) (q : Q),D u q=x} ⊔
      Submodule.span ℂ (⋃ i,Set.range (J i)) := by
  classical
  let S := Submodule.span ℂ {x | ∃ u b,D u b=x}
  let I := Submodule.span ℂ {x | ∃ (u : U) (q : Q),D u q=x}
  let O := Submodule.span ℂ (⋃ i,Set.range (J i))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,b,rfl⟩
    let q : Q := ⟨b-(∑ i,emb i (P i b)),hQ b⟩
    have H : b=(q:B)+(∑ i,emb i (P i b)) := by dsimp [q]; abel
    have hi : D u q∈I⊔O := (show I≤I⊔O from le_sup_left)
      (Submodule.subset_span ⟨u,q,rfl⟩)
    have ho : ∀ i,D u (emb i (P i b))∈I⊔O := by
      intro i
      rw [hD]
      apply (show O≤I⊔O from le_sup_right)
      exact O.smul_mem _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,⟨_,rfl⟩⟩))
    rw [H,map_add,map_sum]
    exact (I⊔O).add_mem hi ((I⊔O).sum_mem (fun i _=>ho i))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,q,rfl⟩
      exact Submodule.subset_span ⟨u,(q:B),rfl⟩
    · apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨z,rfl⟩ := hi
      have e : D (u₀ i) (emb i z)=J i z := by rw [hD,h₀,one_smul]
      exact Submodule.subset_span ⟨u₀ i,emb i z,e⟩

end PPTRank

#print axioms PPTRank.perpendicular_to_actual_group_span
#print axioms PPTRank.whole_old_projection_mem_actual_inner
#print axioms PPTRank.actual_group_split_column_span

