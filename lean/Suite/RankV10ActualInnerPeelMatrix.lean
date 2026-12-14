import Suite.RankV10ActualInnerPeelClosed

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 2600000

theorem actual_inner_matrix_rank_comparison_true_peel
    {A B E E' I I₀ J : Type} [Fintype I] [Fintype I₀] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (a : Basis I ℂ A) (a₀ : Basis I₀ ℂ U) (b : Basis J ℂ B)
    (hFull : ∀ b : B,(∀ a : U,C a b=0)→b=0)
    (hA : Fintype.card I=3) (hU : Fintype.card I₀=2)
    (hRank : Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun p : I₀×J=>C (a₀ p.1) (b p.2))).mulVecLin)=Module.finrank ℂ B+1)
    (hSame : Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun p : I×J=>C (a p.1) (b p.2))).mulVecLin)=Module.finrank ℂ B+1) :
    Module.finrank ℂ (LinearMap.range
      (partialFirst (actualGramMatrix (fun p : I×J=>C (a p.1) (b p.2)))).mulVecLin)≤
    Module.finrank ℂ (LinearMap.range
      (partialFirst (actualGramMatrix (fun p : I₀×J=>C (a₀ p.1) (b p.2)))).mulVecLin) := by
  let D := C.comp U.subtype
  let Dp (a : U) := Cp a
  have G : CrossGram (fun a b=>D a b) (fun a b=>Dp a b) := fun a a' b b'=>g a a' b b'
  have hD : gramSpan D ⊤ ⊤=gramSpan C U ⊤ := by
    unfold gramSpan
    congr 1
    ext z
    constructor
    · rintro ⟨x,_,y,_,rfl⟩
      exact ⟨x,x.property,y,Submodule.mem_top,rfl⟩
    · rintro ⟨x,hx,y,_,rfl⟩
      exact ⟨⟨x,hx⟩,Submodule.mem_top,y,Submodule.mem_top,rfl⟩
  have hDP : primedOldSpan (fun a b=>Dp a b) ⊤=primedOldSpan (fun a b=>Cp a b) U := by
    unfold primedOldSpan
    congr 1
    ext z
    constructor
    · rintro ⟨x,_,y,rfl⟩
      exact ⟨x,x.property,y,rfl⟩
    · rintro ⟨x,hx,y,rfl⟩
      exact ⟨⟨x,hx⟩,Submodule.mem_top,y,rfl⟩
  have hG₀ : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1 := by
    rw [←hD,gramSpan_top_eq_basis_rectangle_span D a₀ b,←matrix_gram_range_finrank_eq_column_span]
    exact hRank
  have hG : Module.finrank ℂ (gramSpan C ⊤ ⊤)=Module.finrank ℂ B+1 := by
    rw [gramSpan_top_eq_basis_rectangle_span C a b,←matrix_gram_range_finrank_eq_column_span]
    exact hSame
  have hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤ := by
    have H := gramSpan_mono C (show U≤⊤ from le_top) (show (⊤:Submodule ℂ B)≤⊤ from le_rfl)
    by_contra h
    have HH := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne H h)
    omega
  have H := actual_inner_rank_comparison_with_true_peeling C U Cp g hOld hFull hG₀
    ((Module.finrank_eq_card_basis a).trans hA) ((Module.finrank_eq_card_basis a₀).trans hU)
  rw [actual_partial_matrix_rank_eq_primed_span C Cp g a b]
  change _ ≤ Module.finrank ℂ (LinearMap.range
    (partialFirst (actualGramMatrix (fun p : I₀×J=>D (a₀ p.1) (b p.2)))).mulVecLin)
  rw [actual_partial_matrix_rank_eq_primed_span D Dp G a₀ b,hDP]
  exact H

end PPTRank

#print axioms PPTRank.actual_inner_matrix_rank_comparison_true_peel
