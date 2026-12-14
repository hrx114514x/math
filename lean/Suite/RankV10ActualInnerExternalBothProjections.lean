import Suite.RankV10ActualInnerExternalSpanSplit

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 3700000

def primedInnerGroupSpanOn {A B E' : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (Cp : A→B→ₗ[ℂ] E') (U : Submodule ℂ A) (Q : Submodule ℂ B) :
    Submodule ℂ E' := Submodule.span ℂ {z | ∃ (u : U) (q : Q),Cp u q=z}

/-- Same genuine inner/external split and genuine whole-old projection
restriction on both original Gram sides. No equality of projections
or old Gram decomposition is provided as input. -/
theorem actual_normalized_groups_split_and_restrict_both_projections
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
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b=>Cp a b) U
    let I := gramSpan C U Q
    let Ip := primedInnerGroupSpanOn Cp U Q
    let O := Submodule.span ℂ (⋃ i, Set.range (J i))
    let Op := Submodule.span ℂ (⋃ i, Set.range (Jp i))
    S=I⊔O ∧ Sp=Ip⊔Op ∧ I≤Oᗮ ∧ Ip≤Opᗮ ∧
    ∀ a b,b∈Q →
      S.orthogonalProjectionFn (C a b)∈I ∧ Sp.orthogonalProjectionFn (Cp a b)∈Ip := by
  classical
  let Q := ⨅ i, LinearMap.ker (P i)
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b=>Cp a b) U
  let I := gramSpan C U Q
  let Ip := primedInnerGroupSpanOn Cp U Q
  let O := Submodule.span ℂ (⋃ i, Set.range (J i))
  let Op := Submodule.span ℂ (⋃ i, Set.range (Jp i))
  have qsplit (b : B) : b-(∑ i,emb i (P i b))∈Q := by
    rw [Submodule.mem_iInf]
    intro i
    rw [LinearMap.mem_ker,map_sub,map_sum,Finset.sum_eq_single i,hP,sub_self]
    · intro j _ hji
      exact crossP i j hji.symm _
    · simp
  have ker (b : B) (hb : b∈Q) (i : ι) : P i b=0 :=
    LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hb) i)
  have hS : S = Submodule.span ℂ {x | ∃ (u : U) (b : B),C u b=x} := by
    unfold S gramSpan
    congr 1
    ext x
    constructor
    · rintro ⟨u,hu,b,_,rfl⟩
      exact ⟨⟨u,hu⟩,b,rfl⟩
    · rintro ⟨u,b,rfl⟩
      exact ⟨u,u.property,b,Submodule.mem_top,rfl⟩
  have hSp : Sp = Submodule.span ℂ {x | ∃ (u : U) (b : B),Cp u b=x} := by
    unfold Sp primedOldSpan
    congr 1
    ext x
    constructor
    · rintro ⟨u,hu,b,rfl⟩
      exact ⟨⟨u,hu⟩,b,rfl⟩
    · rintro ⟨u,b,rfl⟩
      exact ⟨u,u.property,b,rfl⟩
  have hI : I = Submodule.span ℂ {x | ∃ (u : U) (q : Q),C u q=x} := by
    unfold I gramSpan
    congr 1
    ext x
    constructor
    · rintro ⟨u,hu,b,hb,rfl⟩
      exact ⟨⟨u,hu⟩,⟨b,hb⟩,rfl⟩
    · rintro ⟨u,b,rfl⟩
      exact ⟨u,u.property,b,b.property,rfl⟩
  have hsplit : S=I⊔O := by
    rw [hS,hI]
    exact actual_group_split_column_span (fun u : U=> C u) Q emb P
      (fun i=>J i) (fun i u=>l i u) u₀ qsplit old hu₀
  have hsplitp : Sp=Ip⊔Op := by
    rw [hSp]
    exact actual_group_split_column_span (fun u : U=> Cp u) Q emb P
      (fun i=>Jp i) (fun i u=>star (l i u)) u₀ qsplit oldp (fun i=>by change star (l i (u₀ i))=1; rw [hu₀,star_one])
  choose M _ row rowp _ _ using
    (fun i=>normalized_group_whole_old_projections C Cp g U (l i) (emb i) (P i)
      (hP i) (J i) (Jp i) (fun u=>old u i) (fun u=>oldp u i) (u₀ i) (hu₀ i)
      (gen i) (cover i) (sep i))
  have proj (a : A) (b : B) (hb : b∈Q) : C a b∈Oᗮ :=
    perpendicular_to_actual_group_span (fun i=>J i) _ (fun i y=>by
      rw [row,ker b hb i,map_zero,inner_zero_right])
  have projp (a : A) (b : B) (hb : b∈Q) : Cp a b∈Opᗮ :=
    perpendicular_to_actual_group_span (fun i=>Jp i) _ (fun i y=>by
      rw [rowp,ker b hb i,map_zero,inner_zero_right])
  have oi : I≤Oᗮ := by
    rw [hI]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,q,rfl⟩
    exact proj u q q.property
  have oip : Ip≤Opᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,q,rfl⟩
    exact projp u q q.property
  refine ⟨hsplit,hsplitp,oi,oip,?_⟩
  exact fun a b hb=>⟨whole_old_projection_mem_actual_inner S I O hsplit oi _ (proj a b hb),
    whole_old_projection_mem_actual_inner Sp Ip Op hsplitp oip _ (projp a b hb)⟩

end PPTRank

#print axioms PPTRank.actual_normalized_groups_split_and_restrict_both_projections

