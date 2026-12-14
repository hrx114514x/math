import Suite.RankV10LiteralEdgeBoundBase
import Suite.RankV10PPTMatrixBirank
open scoped InnerProductSpace Matrix ComplexOrder
namespace PPTRank
set_option maxHeartbeats 700000

/-- Matrix-only form of the first rank-bound theorem. The actual Gram
realizations are constructed from the two PSD hypotheses and carry
exactly the dimensions of their column spans. -/
theorem edge_ppt_matrix_first_local_rank_le_three_rank_surplus
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → x=0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → y=0)
    (edge : LiteralPPTEdge X)
    (d : ℕ)
    (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d) :
    Fintype.card I≤3*d := by
  classical
  obtain ⟨D,Dp,hD,hDp,g⟩ := ppt_has_crossed_columns X hX hP
  let C := exactSpanFamily (euclideanColumn D)
  let Cp (x : I → ℂ) := exactSpanFamily (euclideanColumn Dp) (fun i => star (x i))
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
  have noRows : NoMatchedProductRow (fun x y => C x y) (fun x y => Cp x y) :=
    @literal_ppt_edge_excludes_matched_product_rows (I→ℂ) (J→ℂ)
      (Submodule.span ℂ (Set.range (euclideanColumn D)))
      (Submodule.span ℂ (Set.range (euclideanColumn Dp))) I J
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      C Cp gg a b X hM edge
  have result : Module.finrank ℂ (I → ℂ) ≤ 3*d :=
    @row_exclusion_first_dimension_le_three_surplus (I → ℂ) (J → ℂ)
      (Submodule.span ℂ (Set.range (euclideanColumn D)))
      (Submodule.span ℂ (Set.range (euclideanColumn Dp)))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      C Cp gg hI hJ noRows d hE
  exact (show Module.finrank ℂ (I → ℂ)=Fintype.card I from Module.finrank_fintype_fun_eq_card ℂ) ▸ result

#print axioms edge_ppt_matrix_first_local_rank_le_three_rank_surplus

/-- Matrix-only form of the first rank-bound theorem. The actual Gram
realizations are constructed from the two PSD hypotheses and carry
exactly the dimensions of their column spans. -/
theorem edge_ppt_matrix_saturated_rank_surplus_one_is_product_free
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → x=0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → y=0)
    (edge : LiteralPPTEdge X)
    (hI₃ : 3≤Fintype.card I)
    (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+1)
    (x : I→ℂ) (y : J→ℂ) (hn : (fun p : I×J => x p.1*y p.2)≠0) :
    (fun p : I×J => x p.1*y p.2) ∉ LinearMap.range X.mulVecLin := by
  classical
  obtain ⟨D,Dp,hD,hDp,g⟩ := ppt_has_crossed_columns X hX hP
  let C := exactSpanFamily (euclideanColumn D)
  let Cp (x : I → ℂ) := exactSpanFamily (euclideanColumn Dp) (fun i => star (x i))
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
      Module.finrank ℂ (J → ℂ)+1 := by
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
    exact hr.symm.trans (hSurp.trans (congrArg (fun n : ℕ => n+1) (show Module.finrank ℂ (J → ℂ)=Fintype.card J from Module.finrank_fintype_fun_eq_card ℂ).symm))
  have hA : 3≤Module.finrank ℂ (I→ℂ) := by simpa only [Module.finrank_fintype_fun_eq_card] using hI₃
  exact @literal_ppt_edge_surplus_one_saturated_has_product_free_range (I→ℂ) (J→ℂ)
    (Submodule.span ℂ (Set.range (euclideanColumn D)))
    (Submodule.span ℂ (Set.range (euclideanColumn Dp))) I J
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    C Cp gg hI hJ a b X hM edge hA hE x y hn

#print axioms edge_ppt_matrix_saturated_rank_surplus_one_is_product_free

end PPTRank
