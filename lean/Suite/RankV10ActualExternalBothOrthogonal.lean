import Suite.RankV10ActualInnerExternalBothProjections
import Suite.RankV10ActualSecondProjectionSummand

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 4300000

private theorem whole_projection_in_external_forces_inner_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S I O : Submodule ℂ E) (ile : I≤S) (io : I≤Oᗮ) (x : E)
    (h : S.orthogonalProjectionFn x∈O) : x∈Iᗮ := by
  have hor := Submodule.orthogonal_le ile (S.sub_orthogonalProjection_mem_orthogonal x)
  have hp : S.orthogonalProjectionFn x∈Iᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (io hy) _ h)
  have he : x=(x-S.orthogonalProjectionFn x)+S.orthogonalProjectionFn x := by abel
  rw [he]
  exact (Iᗮ).add_mem hor hp

/-- Both external group images, including all extra first directions,
are genuinely orthogonal to the retained old inner spans. -/
theorem actual_external_columns_orthogonal_to_both_inner_spans
    {A B E E' ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (l : ι→U→ₗ[ℂ] ℂ)
    (n K : ι→Type) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i)→ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x,P i (emb i x)=x)
    (crossP : ∀ i j,i≠j→∀ x,P i (emb j x)=0)
    (J : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E)
    (Jp : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E')
    (old : ∀ (u : U) i x,C u (emb i x)=l i u • J i x)
    (oldp : ∀ (u : U) i x,Cp u (emb i x)=star (l i u) • Jp i x)
    (u₀ : ι→U) (hu₀ : ∀ i,l i (u₀ i)=1)
    (gen : ∀ i,K i→B)
    (cover : ∀ i b,b-emb i (P i b)∈Submodule.span ℂ (Set.range (gen i)))
    (sep : ∀ i k,∃ u : U,l i u=1∧C u (gen i k)=0) :
    let Q := ⨅ i, LinearMap.ker (P i)
    let I := gramSpan C U Q
    let Ip := primedInnerGroupSpanOn Cp U Q
    let Ext := Submodule.span ℂ (⋃ i,Set.range (emb i))
    ∀ a b,b∈Ext → C a b∈Iᗮ ∧ Cp a b∈Ipᗮ := by
  classical
  let Q := ⨅ i, LinearMap.ker (P i)
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b=>Cp a b) U
  let I := gramSpan C U Q
  let Ip := primedInnerGroupSpanOn Cp U Q
  let O := Submodule.span ℂ (⋃ i, Set.range (J i))
  let Op := Submodule.span ℂ (⋃ i, Set.range (Jp i))
  let Ext := Submodule.span ℂ (⋃ i,Set.range (emb i))
  obtain ⟨hs,hsp,oi,oip,_⟩ := actual_normalized_groups_split_and_restrict_both_projections
    C Cp g U l n K emb P hP crossP J Jp old oldp u₀ hu₀ gen cover sep
  choose M _ _ _ proj projp using
    (fun i=>normalized_group_whole_old_projections C Cp g U (l i) (emb i) (P i)
      (hP i) (J i) (Jp i) (fun u=>old u i) (fun u=>oldp u i) (u₀ i) (hu₀ i)
      (gen i) (cover i) (sep i))
  change S=I⊔O at hs
  change Sp=Ip⊔Op at hsp
  have iS : I≤S := by rw [hs]; exact le_sup_left
  have ipS : Ip≤Sp := by rw [hsp]; exact le_sup_left
  have axis (a : A) (i : ι) (y : EuclideanSpace ℂ (n i)) :
      C a (emb i y)∈Iᗮ ∧ Cp a (emb i y)∈Ipᗮ := by
    constructor
    · apply whole_projection_in_external_forces_inner_orthogonal S I O iS oi
      rw [proj]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,⟨_,rfl⟩⟩)
    · apply whole_projection_in_external_forces_inner_orthogonal Sp Ip Op ipS oip
      rw [projp]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,⟨_,rfl⟩⟩)
  change ∀ (a : A) (b : B), b∈Ext → C a b∈Iᗮ ∧ Cp a b∈Ipᗮ
  intro a b hb
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y,rfl⟩ := hi
    exact axis a i y
  · simp
  · intro x y _ _ hx hy
    exact ⟨by rw [map_add]; exact (Iᗮ).add_mem hx.1 hy.1,
      by rw [map_add]; exact (Ipᗮ).add_mem hx.2 hy.2⟩
  · intro t x _ hx
    exact ⟨by rw [map_smul]; exact (Iᗮ).smul_mem _ hx.1,
      by rw [map_smul]; exact (Ipᗮ).smul_mem _ hx.2⟩

end PPTRank

#print axioms PPTRank.actual_external_columns_orthogonal_to_both_inner_spans

