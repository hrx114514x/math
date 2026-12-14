import Suite.RankV10ActualProductFreeThreeCorePurePacketStop
import Suite.RankV10OversizeSurplusOneCoreThree
import Suite.RankV10ActualPurePacketEffectiveCore
import Suite.RankV10ActualPureSecondPeelingExists
namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 2800000

/-- The original surplus-one compression cannot reach d+2. The proof
uses the actual pure packet and product-free first-three core,
and leaves only the tight case m=d+1 of the stronger Stop(1). -/
theorem literal_extreme_surplus_one_first_dimension_le_d_succ
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (hd : 2≤d) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (U : Submodule ℂ A) (hU : surplus C U=1)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ) • X) :
    Module.finrank ℂ U≤d+1 := by
  classical
  by_contra! big
  let C₀ := C.comp U.subtype
  let Cp₀ := Cp.comp U.subtype
  have g₀ : CrossGram (fun a b => C₀ a b) (fun a b => Cp₀ a b) := fun a v b y => g a v b y
  obtain ⟨P⟩ := actual_pure_second_peeling_packet_exists C₀ (fun a b => Cp₀ a b) g₀
  obtain ⟨T,S,f,D,Dp,hf,hD,gD,hT,hB,hSecond,hSpan,hPres,hdS⟩ :=
    actual_effective_retained_core_of_pure_packet C₀ Cp₀ g₀ P
  have hEq : surplus C₀ ⊤=surplus C U := by
    have H := surplus_first_restriction_eq_of_map C U ⊤
    rw [Submodule.map_top,Submodule.range_subtype] at H
    exact H
  have hdimS : Module.finrank ℂ S=Module.finrank ℂ P.retained+1 := by rw [hdS,hEq,hU]
  have hLift (V : Submodule ℂ T) : surplus C ((V.comap f).map U.subtype)=surplus D V :=
    (surplus_first_restriction_eq_of_map C U (V.comap f)).symm.trans (hPres V)
  let tB := Module.finBasis ℂ T
  let qB := Module.finBasis ℂ P.retained
  let M := actualGramMatrix (fun p : Fin (Module.finrank ℂ T)×Fin (Module.finrank ℂ P.retained) =>
    D (tB p.1) (qB p.2))
  obtain ⟨h3,hFree⟩ := oversize_old_surplus_one_effective_core_product_free_three C
    (fun a => Cp a) g fullA fullB noRows d dimE U (by omega) f hf D
    (fun a => Dp a) gD hT hB hSpan hdimS hSecond hLift tB qB M rfl
  let t : Basis (Fin 3) ℂ T := tB.reindex (finCongr h3)
  let K := actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) => D (t p.1) (qB p.2))
  obtain ⟨h3',hFree'⟩ := oversize_old_surplus_one_effective_core_product_free_three C
    (fun a => Cp a) g fullA fullB noRows d dimE U (by omega) f hf D
    (fun a => Dp a) gD hT hB hSpan hdimS hSecond hLift t qB K rfl
  have hbasis : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) =>
      D (t p.1) (qB p.2)))=gramSpan D ⊤ ⊤ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact Submodule.subset_span ⟨t i,Submodule.mem_top,qB j,Submodule.mem_top,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      rw [←t.sum_repr x,←qB.sum_repr y]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩))
  have hRank : Module.finrank ℂ (LinearMap.range K.mulVecLin)=Module.finrank ℂ P.retained+1 := by
    dsimp [K]
    rw [matrix_gram_range_finrank_eq_column_span,hbasis,hSpan,finrank_top,hdimS]
  have ha := Submodule.finrank_le U
  exact actual_product_free_three_core_with_pure_packet_excludes_extreme C Cp g fullA U P f hf
    D S.subtypeₗᵢ hD hT hB t (by omega) a b X hX extreme K rfl hRank hFree'

#print axioms literal_extreme_surplus_one_first_dimension_le_d_succ
end PPTRank
