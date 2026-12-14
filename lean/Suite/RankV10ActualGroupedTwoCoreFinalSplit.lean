import Suite.RankV10ActualInnerSectionNontrivial
namespace PPTRank
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 4100000

/-- End of the actual two-first-rank stopping argument. The shifted
section of the literal grouped old packet supplies a genuine nonzero
PPT direct summand, without assuming any external projector facts,
a coordinate separation of the original matrix, or its in/out ranks. -/
theorem actual_grouped_two_core_fixed_section_excludes_extreme
    {A B E E' ι I₀ J₀ : Type} [Fintype ι] [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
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
    (sep : ∀ i k,∃ u : U,l i u=1∧C u (gen i k)=0)
    (T : Submodule ℂ B) (π : B→ₗ[ℂ] T)
    (tQ : ∀ t : T,∀ i,P i t=0)
    (rem : ∀ b,(∀ i,P i b=0)→b-(π b:B)∈zeroFiber C U)
    (fullIn : ∀ t : T,(∀ u : U,C u t=0)→t=0)
    (nt : ∃ t : T,t≠0) (k : ∃ u : U,u≠0∧∀ t : T,C u t=0)
    (s : T→ₗ[ℂ] zeroFiber C U)
    (factor : ∀ (a : A) (t : T),
      C a ((t:B)-(s t:B))∈gramSpan C U T ∧
      Cp a ((t:B)-(s t:B))∈primedInnerGroupSpanOn Cp U T)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun i : I₀×J₀=>C (a i.1) (b i.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ)•X) :
    False := by
  let Q := ⨅ i, LinearMap.ker (P i)
  let Ext := Submodule.span ℂ (⋃ i, Set.range (emb i))
  let I := gramSpan C U Q
  let Ip := primedInnerGroupSpanOn Cp U Q
  have ht : T≤Q := by
    intro x hx
    apply (Submodule.mem_iInf _).mpr
    exact fun i=> LinearMap.mem_ker.mpr (tQ ⟨x,hx⟩ i)
  have rq (x : B) (hx : x∈Q) : x-(π x:B)∈zeroFiber C U :=
    rem x (fun i=>LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
  have vq : zeroFiber C U≤Q := actual_old_zero_fiber_le_normalized_common_kernel
    C Cp g U l n K emb P hP J Jp old oldp u₀ hu₀ gen cover sep
  have cQ : IsCompl Q Ext := actual_group_kernel_and_external_are_complementary emb P hP crossP
  obtain ⟨_,c⟩ := complement_from_true_inner_section_and_residual C U T Q Ext cQ vq ht π rq fullIn
  have eo : ∀ x y,y∈Ext → C x y∈Iᗮ ∧ Cp x y∈Ipᗮ :=
    actual_external_columns_orthogonal_to_both_inner_spans
      C Cp g U l n K emb P hP crossP J Jp old oldp u₀ hu₀ gen cover sep
  have pMono : primedInnerGroupSpanOn Cp U T ≤ Ip := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,rfl⟩
    exact Submodule.subset_span ⟨u,⟨t,ht t.property⟩,rfl⟩
  have iS : I≤gramSpan C U ⊤ := gramSpan_mono C le_rfl le_top
  have ipS : Ip≤primedOldSpan (fun a b=>Cp a b) U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,rfl⟩
    exact Submodule.subset_span ⟨u,u.property,t,rfl⟩
  have iMono : gramSpan C U T≤I := gramSpan_mono C le_rfl ht
  obtain ⟨nonzero,proper⟩ := genuine_inner_section_both_blocks_nontrivial
    C U T Ext c s fullA fullIn nt k
  refine actual_fixed_shift_complement_excludes_extreme C Cp g fullB U T Ext I Ip
    iS ipS c s ?_ eo nonzero proper a b X hX extreme
  exact fun a t=>⟨iMono (factor a t).1,pMono (factor a t).2⟩

end PPTRank

#print axioms PPTRank.actual_grouped_two_core_fixed_section_excludes_extreme

