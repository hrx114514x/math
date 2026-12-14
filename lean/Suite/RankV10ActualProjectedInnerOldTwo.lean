import Suite.RankV10ActualInnerPeelMatrix
import Suite.RankV10ActualInnerAdjoinedGram
import Suite.RankV10ActualInnerRankComparisonZero

namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder BigOperators
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 160000

noncomputable def actualInnerOldCoordinateEmbed (I : Type 0) : (I→ℂ)→ₗ[ℂ](Option I→ℂ) where
  toFun x i := i.elim 0 x
  map_add' x y := by ext i; cases i <;> simp
  map_smul' t x := by ext i; cases i <;> simp

theorem actualInnerOldCoordinateEmbed_inj (I : Type 0) :
    Function.Injective (actualInnerOldCoordinateEmbed I) := by
  intro x y h
  funext i
  exact congrFun h (some i)

theorem actual_inner_embed_basis_vector {I : Type 0} [Fintype I] [DecidableEq I] (i : I) :
    actualInnerOldCoordinateEmbed I (Pi.basisFun ℂ I i)=Pi.basisFun ℂ (Option I) (some i) := by
  funext j
  cases j <;> simp [actualInnerOldCoordinateEmbed,Pi.basisFun_apply,Pi.single_apply,eq_comm]

theorem actual_inner_contract_basis_vector {I J : Type 0} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (W : I→J→EuclideanSpace ℂ (I×J)) (i : I) (j : J) :
    contractLinear W (Pi.basisFun ℂ I i) (Pi.basisFun ℂ J j)=W i j := by
  change (∑ p : I×J,(Pi.basisFun ℂ I i p.1*Pi.basisFun ℂ J j p.2)•W p.1 p.2)=_
  rw [Fintype.sum_prod_type]
  simp [Pi.basisFun_apply,Pi.single_apply,ite_mul,mul_ite,ite_smul,Finset.sum_ite_eq,eq_comm]

/-- Put the genuine Option I adjoined inner Gram into its literal
three-dimensional coordinate space, and prove the old/new partial
rank bound on those exact raw matrices. No hUpper is assumed. -/
theorem actual_projected_inner_rank_upper_of_old_two
    {I J E E' : Type 0} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (c : I→J→E) (cp : I→J→E') (d : J→E) (dp : J→E')
    (cross : CrossGram c cp)
    (mixed : ∀ i j k,⟪cp i j,dp k⟫_ℂ=⟪d j,c i k⟫_ℂ)
    (spanOld : Submodule.span ℂ (Set.range fun p : I×J=>cp p.1 p.2)=⊤)
    (pos : (actualGramMatrix d-actualGramMatrix dp).PosSemidef)
    (dimI : Fintype.card I=2)
    (oldFull : ∀ y : J→ℂ,(∀ i, (∑ j,y j•c i j)=0)→y=0)
    (oldRank : Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun p : I×J=>c p.1 p.2)).mulVecLin)=Fintype.card J+1)
    (inOld : ∀ j,d j∈Submodule.span ℂ (Set.range fun p : I×J=>c p.1 p.2)) :
    Module.finrank ℂ (LinearMap.range (partialFirst
       (actualGramMatrix (fun p : Option I×J=>p.1.elim (d p.2) (fun i=>c i p.2)))).mulVecLin) ≤
       Module.finrank ℂ (LinearMap.range (actualGramMatrix (fun p : I×J=>cp p.1 p.2)).mulVecLin) := by
  classical
  let D (p : Option I×J) := p.1.elim (d p.2) (fun i=>c i p.2)
  let X := actualGramMatrix D
  obtain ⟨hX,hP,_⟩ := actual_projected_inner_extension_PPT_and_increment c cp d dp cross mixed spanOld pos
  obtain ⟨L,Lp,hL,hLp,gL⟩ := ppt_has_crossed_columns X hX hP
  let C := contractLinear (fun a b=>euclideanColumn L (a,b))
  let Cp (a : Option I→ℂ) := contractLinear (fun x y=>euclideanColumn Lp (x,y)) (fun i=>star (a i))
  have g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b) := crossGram_contract gL
  let U := LinearMap.range (actualInnerOldCoordinateEmbed I)
  let a := Pi.basisFun ℂ (Option I)
  let b := Pi.basisFun ℂ J
  let e := LinearEquiv.ofInjective (actualInnerOldCoordinateEmbed I) (actualInnerOldCoordinateEmbed_inj I)
  let a₀ : Basis I ℂ U := (Pi.basisFun ℂ I).map e
  have ha₀ (i : I) : (a₀ i : Option I→ℂ)=a (some i) := actual_inner_embed_basis_vector i
  have ev (i : Option I) (j : J) : C (a i) (b j)=euclideanColumn L (i,j) :=
    actual_inner_contract_basis_vector _ i j
  have Xc : actualGramMatrix (fun p : Option I×J=>C (a p.1) (b p.2))=X := by
    ext i j
    change ⟪C (a i.1) (b i.2),C (a j.1) (b j.2)⟫_ℂ=X i j
    rw [ev,ev,inner_euclideanColumn,←hL]
  have Xc₀ : actualGramMatrix (fun p : I×J=>C (a₀ p.1) (b p.2))=
      actualGramMatrix (fun p : I×J=>c p.1 p.2) := by
    ext i j
    change ⟪C (a₀ i.1) (b i.2),C (a₀ j.1) (b j.2)⟫_ℂ=_
    rw [ha₀,ha₀,ev,ev,inner_euclideanColumn,←hL]
    rfl
  have Xcp₀ : partialFirst (actualGramMatrix (fun p : I×J=>c p.1 p.2))=
      actualGramMatrix (fun p : I×J=>cp p.1 p.2) := by
    ext i j
    exact (cross i.1 j.1 i.2 j.2).symm
  have spanEq : Submodule.span ℂ (Set.range D)=
      Submodule.span ℂ (Set.range fun p : I×J=>c p.1 p.2) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      cases i with
      | none => exact inOld j
      | some i => exact Submodule.subset_span ⟨(i,j),rfl⟩
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      exact ⟨(some i,j),rfl⟩
  have rankX : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+1 := by
    unfold X
    rw [matrix_gram_range_finrank_eq_column_span,spanEq,←matrix_gram_range_finrank_eq_column_span]
    exact oldRank
  have full : ∀ y : J→ℂ,(∀ x : U,C x y=0)→y=0 := by
    intro y hy
    apply oldFull y
    intro i
    have H := hy (a₀ i)
    have he : C (a₀ i) y = ∑ j,y j•euclideanColumn L (some i,j) := by
      have hy' : y=∑ j,y j•b j := by simpa [b] using (b.sum_repr y).symm
      conv_lhs => rw [hy']
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,ha₀,ev]
    rw [he] at H
    have hin (j k : J) :
        ⟪euclideanColumn L (some i,j),euclideanColumn L (some i,k)⟫_ℂ=⟪c i j,c i k⟫_ℂ := by
      rw [inner_euclideanColumn,←hL]
      rfl
    apply (@inner_self_eq_zero ℂ _ _ _ _).mp
    calc
      _ = ⟪∑ j,y j•euclideanColumn L (some i,j),∑ j,y j•euclideanColumn L (some i,j)⟫_ℂ := by
        simp_rw [sum_inner,inner_sum,inner_smul_left,inner_smul_right,hin]
      _ = _ := by rw [H,inner_zero_left]
  have hJB : Module.finrank ℂ (J→ℂ)=Fintype.card J := Module.finrank_eq_card_basis b
  have hI' : Fintype.card (Option I)=3 := by rw [Fintype.card_option,dimI]
  have H := actual_inner_matrix_rank_comparison_true_peel C U Cp g a a₀ b full hI' dimI
    (by rw [Xc₀,hJB]; exact oldRank) (by rw [Xc,hJB]; exact rankX)
  rwa [Xc,Xc₀,Xcp₀] at H

theorem actual_projected_inner_norm_eq_of_old_two
    {I J E E' : Type 0} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (c : I→J→E) (cp : I→J→E') (d : J→E) (dp : J→E')
    (cross : CrossGram c cp)
    (mixed : ∀ i j k,⟪cp i j,dp k⟫_ℂ=⟪d j,c i k⟫_ℂ)
    (spanOld : Submodule.span ℂ (Set.range fun p : I×J=>cp p.1 p.2)=⊤)
    (pos : (actualGramMatrix d-actualGramMatrix dp).PosSemidef)
    (dimI : Fintype.card I=2)
    (oldFull : ∀ y : J→ℂ,(∀ i, (∑ j,y j•c i j)=0)→y=0)
    (oldRank : Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun p : I×J=>c p.1 p.2)).mulVecLin)=Fintype.card J+1)
    (inOld : ∀ j,d j∈Submodule.span ℂ (Set.range fun p : I×J=>c p.1 p.2)) :
    ∀ x : J→ℂ,‖∑ j,x j•d j‖^2 = ‖∑ j,x j•dp j‖^2 := by
  have upper := actual_projected_inner_rank_upper_of_old_two (I:=I) (J:=J) (E:=E) (E':=E')
    c cp d dp cross mixed spanOld pos dimI oldFull oldRank inOld
  exact actual_inner_no_primed_rank_gain_forces_norm_equality c cp d dp cross mixed spanOld pos upper

end PPTRank

#print axioms PPTRank.actual_projected_inner_rank_upper_of_old_two
#print axioms PPTRank.actual_projected_inner_norm_eq_of_old_two
