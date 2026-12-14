import Suite.RankV10ActualLiteralTwoCoreStopped
import Suite.RankV10ActualExtremeCrossGramBasesNoMatched
import Suite.RankV10PPTMatrixBirank
open scoped InnerProductSpace Matrix ComplexOrder
namespace PPTRank
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

/-- Matrix-only form of the original sharp rank-bound theorem. The actual Gram
realizations are constructed from the two PSD hypotheses and carry
exactly the dimensions of their column spans. -/
theorem extreme_ppt_matrix_first_local_rank_le_three_rank_surplus_sub_two
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → x=0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → y=0)
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (d : ℕ) (hd : 2≤d)
    (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d) :
    Fintype.card I≤3*d-2 := by
  classical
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
  have result : Module.finrank ℂ (I→ℂ)≤3*d-2 :=
    @literal_extreme_ppt_first_dimension_le_three_surplus_sub_two_complete
      (I→ℂ) (J→ℂ) (Submodule.span ℂ (Set.range (euclideanColumn D)))
      (Submodule.span ℂ (Set.range (euclideanColumn Dp))) I J
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      C Cp gg hI hJ noRow d hd hE hGramSpan a b X hM extreme
  exact (show Module.finrank ℂ (I → ℂ)=Fintype.card I from Module.finrank_fintype_fun_eq_card ℂ) ▸ result

#print axioms extreme_ppt_matrix_first_local_rank_le_three_rank_surplus_sub_two

end PPTRank
