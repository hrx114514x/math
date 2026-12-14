import Suite.RankV10ActualOneRelationFullSurplusOneBudget
import Suite.RankV10ActualOneRelationCoreFromProductRows
import Suite.RankV10ActualPurePacketCoreImage
import Suite.RankV10ProductContainingExactRankExpansion
namespace PPTRank
open scoped InnerProductSpace Matrix
set_option maxHeartbeats 4200000

/-- Original Stop(1), product-containing retained core branch. Its
tight dimensional conclusion comes from the actual old peeled
coordinates and an actual rank-length product expansion of the
retained core, rather than supplied group certificates. -/
theorem actual_product_containing_surplus_one_retained_core_sharp_stop
    {A B E E' T S₀ I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] [FiniteDimensional ℂ S₀]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0)
    (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (U : Submodule ℂ A) (P : ActualPureSecondPeeling (C.comp U.subtype))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (s : surplus C U=1)
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (D : T→ₗ[ℂ] P.retained→ₗ[ℂ] S₀) (Dp : T→P.retained→ₗ[ℂ] E')
    (J : S₀→ₗᵢ[ℂ] E) (hD : ∀ u : U,∀ b : P.retained,J (D (f u) b)=C u b)
    (gD : CrossGram (fun a b=>D a b) (fun a b=>Dp a b))
    (fullT : ∀ a,(∀ b,D a b=0)→a=0) (fullQ : ∀ b,(∀ a,D a b=0)→b=0)
    (dimT : 3≤Module.finrank ℂ T)
    (spanD : gramSpan D ⊤ ⊤=⊤)
    (dimS : Module.finrank ℂ S₀=Module.finrank ℂ P.retained+1)
    (two : ∀ b : P.retained,b≠0→2≤Module.finrank ℂ (LinearMap.range (D.flip b)))
    (e : Basis I₀ ℂ (⊤ : Submodule ℂ T)) (b : Basis J₀ ℂ P.retained)
    (x : I₀→ℂ) (y : J₀→ℂ)
    (hn : (fun ij : I₀×J₀=>x ij.1*y ij.2)≠0)
    (hr : (fun ij : I₀×J₀=>x ij.1*y ij.2)∈
      LinearMap.range (actualGramMatrix (fun ij : I₀×J₀=>D (e ij.1) (b ij.2))).mulVecLin) :
    Module.finrank ℂ U≤d := by
  classical
  let n := Fin (Module.finrank ℂ P.retained+1)
  obtain ⟨w,l,r,prod⟩ := product_containing_surplus_one_has_exact_orthonormal_product_rows
    D (fun a q=>Dp a q) gD fullT dimT dimS two e b x y hn hr Dp (fun _ _=>rfl)
  have hdim : Module.finrank ℂ P.retained+1=Fintype.card n := (Fintype.card_fin _).symm
  obtain ⟨L,R,prodR,chart,lnz,pair,_⟩ :=
    actual_rank_surplus_one_product_rows_have_normalized_core_chart D fullT fullQ spanD hdim two w l r prod
  obtain ⟨v,coreRow,plainRow⟩ := actual_pure_packet_lifts_core_orthonormal_product_rows
    C U P f hf D J hD spanD w L (fun i=>(LinearMap.proj i).comp R) prodR
  let I : Finset (n⊕P.index) := Finset.univ.map Function.Embedding.inl
  let L0 : (n⊕P.index)→U→ₗ[ℂ]ℂ := Sum.elim (fun i=>(L i).comp f) P.func
  obtain ⟨F,hFc,hFp,rangeF⟩ :=
    actual_pure_packet_adds_free_coordinates_to_core_hyperplane C U P Finset.univ R chart
  have rows (i : n⊕P.index) (u : U) (b : B) :
      ⟪(v i:E),C u b⟫_ℂ=L0 i u*F b i := by
    cases i with
    | inl i => simpa [L0,hFc] using coreRow i u b
    | inr j => simpa [L0,hFp] using plainRow j u b
  have l0nz (i : n⊕P.index) : L0 i≠0 := by
    cases i with
    | inl i =>
      intro H
      apply lnz i
      ext t
      obtain ⟨u,rfl⟩ := hf t
      exact LinearMap.congr_fun H u
    | inr j => exact P.func_ne_zero j
  have sep : ∀ i∈I,∀ j∈I,(∃ c:ℂ,L0 i=c • L0 j)→i=j := by
    intro i hi j hj H
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨c,hc⟩ := H
    apply congrArg Sum.inl
    apply pair i j
    refine ⟨c,?_⟩
    ext t
    obtain ⟨u,rfl⟩ := hf t
    exact LinearMap.congr_fun hc u
  have fullL : ∀ t,(∀ i,L i t=0)→t=0 := by
    intro t ht
    apply fullT
    intro q
    apply w.repr.injective
    funext i
    rw [w.repr_apply_apply,prodR,ht,zero_mul,map_zero]
    rfl
  have hSpan : L0 '' (I:Set (n⊕P.index))=Set.range (fun i : n=>(L i).comp f) := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact ⟨j,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Sum.inl i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  have th : 3≤Module.finrank ℂ (Submodule.span ℂ (L0 '' (I:Set (n⊕P.index)))) := by
    rw [hSpan,actual_first_core_product_covectors_pullback_preserves_span_dimension f hf L fullL]
    exact dimT
  exact actual_one_relation_with_core_span_three_has_old_dimension_le_surplus
    C Cp g noRows fullA fullB U d dimE s I F rangeF L0 l0nz sep th v rows

#print axioms actual_product_containing_surplus_one_retained_core_sharp_stop
end PPTRank
