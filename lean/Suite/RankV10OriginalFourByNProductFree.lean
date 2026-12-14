import Suite.RankV10ActualLiteralTwoCoreStopped
import Suite.RankV10ExactProductDeletionBudget
import Suite.RankV10ActualExtremeCrossGramBasesNoMatched
import Suite.RankV10PPTMatrixBirank
open scoped InnerProductSpace Matrix ComplexOrder
namespace PPTRank
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

/-- Original `four-by-n.tex`: a full-support extreme PPT matrix at surplus two
has no product in its range when its first local dimension is at least four.
No hypothesis is imposed on its partial-transpose rank. -/
theorem extreme_ppt_matrix_rank_surplus_two_product_free
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → x=0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → y=0)
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hI4 : 4≤Fintype.card I)
    (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+2)
    (x : I→ℂ) (y : J→ℂ)
    (hn : (fun p : I×J=>x p.1*y p.2)≠0) :
    (fun p : I×J=>x p.1*y p.2)∉LinearMap.range X.mulVecLin := by
  classical
  intro hp
  let d : ℕ := 2
  have hd : 2≤d := le_rfl
  change Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d at hSurp
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ (I×J)) :=
    PiLp.innerProductSpace (𝕜:=ℂ) (fun _ : I×J=>ℂ)
  obtain ⟨D,Dp,hD,hDp,g⟩ := ppt_has_crossed_columns X hX hP
  let C := exactSpanFamily (euclideanColumn D)
  let conjugate : (I→ℂ)→ₛₗ[starRingEnd ℂ](I→ℂ) := {
    toFun := fun x i => star (x i)
    map_add' := fun x y => by funext i; exact map_add (starRingEnd ℂ) _ _
    map_smul' := fun s x => by funext i; exact map_mul (starRingEnd ℂ) _ _ }
  let Cp := (exactSpanFamily (euclideanColumn Dp)).comp conjugate
  have gg : CrossGram (fun a b => C a b) (fun a b => Cp a b) := exactSpanFamily_cross _ _ g
  let a := Pi.basisFun ℂ I
  let b := Pi.basisFun ℂ J
  have hM : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)) :=
    exactSpanFamily_actualGram X D hD
  have hK (x : I → ℂ) (y : J → ℂ) (h : C x y=0) :
      X.mulVec (fun p : I×J => x p.1*y p.2)=0 :=
    exactSpanFamily_contract_kernel X D hD x y h
  have hI (x : I → ℂ) (hx : ∀ y, C x y=0) : x=0 := fullI x fun y => hK x y (hx y)
  have hJ (y : J → ℂ) (hy : ∀ x, C x y=0) : y=0 := fullJ y fun x => hK x y (hy x)
  have hSpan : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))=⊤ :=
    exact_span_family_basis_spans (euclideanColumn D)
  have hE : Module.finrank ℂ (Submodule.span ℂ (Set.range (euclideanColumn D))) =
      Module.finrank ℂ (J → ℂ)+d := by
    let f (p : I×J) := C (a p.1) (b p.2)
    have rank0 : Module.finrank ℂ (LinearMap.range X.mulVecLin) =
        Module.finrank ℂ (LinearMap.range (actualGramMatrix f).mulVecLin) :=
      congrArg (fun Y : Matrix (I×J) (I×J) ℂ => Module.finrank ℂ (LinearMap.range Y.mulVecLin)) hM
    have rank1 := matrix_gram_range_finrank_eq_column_span f
    have rank2 : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) =
        Module.finrank ℂ (Submodule.span ℂ (Set.range (euclideanColumn D))) := by
      have hh : Submodule.span ℂ (Set.range f) = ⊤ := hSpan
      rw [hh,finrank_top]
    have hr := rank0.trans (rank1.trans rank2)
    exact hr.symm.trans (hSurp.trans (congrArg (fun n : ℕ => n+d) (show Module.finrank ℂ (J → ℂ)=Fintype.card J from Module.finrank_fintype_fun_eq_card ℂ).symm))
  have hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin) := by omega
  have noRow : NoMatchedProductRow (fun x y => C x y) (fun x y => Cp x y) :=
    @actual_extreme_cross_gram_bases_no_matched_rows
      (I→ℂ) (J→ℂ) (Submodule.span ℂ (Set.range (euclideanColumn D)))
      (Submodule.span ℂ (Set.range (euclideanColumn Dp))) I J
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      C (fun a => Cp a) gg a b X hM extreme hRank
  have hGramSpan : gramSpan C ⊤ ⊤=⊤ :=
    (gramSpan_top_eq_basis_rectangle_span C a b).trans hSpan
  have zv : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    exact hJ z (fun u=>mem_zeroFiber.mp hz u Submodule.mem_top)
  have top : surplus C ⊤=d := by
    unfold surplus localRankB
    rw [zv,finrank_bot,Nat.sub_zero,hGramSpan,finrank_top,hE]
    omega
  let U : Submodule ℂ (I→ℂ) := ⊤
  let e := a.map Submodule.topEquiv.symm
  have he (i : I) : (e i:I→ℂ)=a i := rfl
  have hrr : (fun ij : I×J=>x ij.1*y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I×J=>C (e ij.1) (b ij.2))).mulVecLin := by
    simpa only [he,←hM] using hp
  have htwo (z : J→ℂ) (hz : z≠0) :
      2≤Module.finrank ℂ (LinearMap.range ((C.comp U.subtype).flip z)) := by
    have hrange : LinearMap.range ((C.comp U.subtype).flip z)=LinearMap.range (C.flip z) := by
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨(u:I→ℂ),rfl⟩
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u,Submodule.mem_top⟩,rfl⟩
    rw [hrange]
    by_contra! h
    by_cases hzrank : Module.finrank ℂ (LinearMap.range (C.flip z))=0
    · have H := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hzrank)
      exact hz (hJ z fun a=>DFunLike.congr_fun H a)
    · exact row_exclusion_has_no_rank_one_second_slice C (fun a b=>Cp a b) gg hJ
        z hz (by omega) noRow
  obtain ⟨W,_,hW,_,_,hsW⟩ :=
    product_in_compression_range_exact_dimension_surplus_step C (fun a b=>Cp a b) gg U e b x y hn hrr htwo
  change surplus C W+1≤surplus C ⊤ at hsW
  have small : surplus C W≤1 := by omega
  have stop := literal_sharp_surplus_one_stop_from_actual_two_core C Cp gg hI hJ noRow
    d hd hE top a b X hM extreme (by
      intro V sV bigV P T S f F Fp hf hF _ hT hB _ hS hDim ht
      exact (actual_tight_two_core_packet_not_extreme C (fun a=>Cp a) gg hI hJ noRow
        d hd hE a b X hM extreme V sV bigV P T S f F hf hF hT hB hS hDim ht).elim) W small
  change Module.finrank ℂ W+1=Module.finrank ℂ (⊤ : Submodule ℂ (I→ℂ)) at hW
  rw [finrank_top,Module.finrank_fintype_fun_eq_card] at hW
  change Module.finrank ℂ W≤2 at stop
  omega

end PPTRank

#print axioms PPTRank.extreme_ppt_matrix_rank_surplus_two_product_free
