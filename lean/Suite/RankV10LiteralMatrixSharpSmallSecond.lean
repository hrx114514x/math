import Suite.RankV10OriginalThreeDTerminal
import Suite.RankV10PPTMatrixBirank
open scoped InnerProductSpace Matrix ComplexOrder
namespace PPTRank
set_option maxHeartbeats 1500000
theorem literal_extreme_ppt_first_dimension_le_terminal_rank_budget
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ A ≤ min d (Module.finrank ℂ B / 2)+2*d := by
  have H := literal_extreme_ppt_first_dimension_le_min_terminal_budget C Cp g fullA fullB
    a b X hX extreme hRank d dimE
  have hV : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact fullB b fun a => mem_zeroFiber.mp hb a (Submodule.mem_top)
  have hS : surplus C ⊤ ≤ d := by
    unfold surplus localRankB
    rw [hV,finrank_bot,Nat.sub_zero]
    have hdim := Submodule.finrank_le (gramSpan C ⊤ ⊤)
    omega
  omega

theorem extreme_ppt_matrix_first_local_rank_le_terminal_rank_budget
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → x=0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → y=0)
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (d : ℕ)
    (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d) :
    Fintype.card I≤min d (Fintype.card J / 2)+2*d := by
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
  have result : Module.finrank ℂ (I → ℂ) ≤ min d (Module.finrank ℂ (J → ℂ) / 2)+2*d :=
    @literal_extreme_ppt_first_dimension_le_terminal_rank_budget (I → ℂ) (J → ℂ)
      (Submodule.span ℂ (Set.range (euclideanColumn D)))
      (Submodule.span ℂ (Set.range (euclideanColumn Dp))) I J
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      C Cp gg hI hJ a b X hM extreme hRank d hE
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at result
  exact result

theorem extreme_ppt_matrix_first_local_rank_le_sharp_surplus_small_second
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → x=0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, X.mulVec (fun p => x p.1*y p.2)=0) → y=0)
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (d : ℕ)
    (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d) (hSmall : Fintype.card J+3≤2*d) :
    Fintype.card I≤3*d-2 := by
  have H := extreme_ppt_matrix_first_local_rank_le_terminal_rank_budget
    X hX hP fullI fullJ extreme hRank d hSurp
  have H' := (min_le_right d (Fintype.card J / 2))
  omega

#print axioms extreme_ppt_matrix_first_local_rank_le_terminal_rank_budget
#print axioms extreme_ppt_matrix_first_local_rank_le_sharp_surplus_small_second
end PPTRank
