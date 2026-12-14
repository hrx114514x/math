import Suite.RankV10OriginalThreeD
import Suite.RankV10InnerRankComparisonProductFree
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- If an extension does not gain actual first support, its primed
Gram columns already lie in the old primed span. This is the direct
rank comparison in the two-dimensional enlarged-inner branch. -/
theorem same_actual_first_support_preserves_primed_gram_span
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (U : Submodule ℂ A)
    (sameFirstRank : Module.finrank ℂ (LinearMap.range (C.comp U.subtype)) =
       Module.finrank ℂ (LinearMap.range C)) :
    primedOldSpan Cp U=primedOldSpan Cp ⊤ := by
  have hle : LinearMap.range (C.comp U.subtype)≤LinearMap.range C := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  have hEq : LinearMap.range (C.comp U.subtype)=LinearMap.range C := by
    by_contra H
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle H)
    omega
  obtain ⟨hsub,_⟩ := primed_sub_and_conj_smul_of_crossgram C Cp g
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨x,_,y,rfl⟩
    exact ⟨x,Submodule.mem_top,y,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,rfl⟩
    have H : C x ∈ LinearMap.range (C.comp U.subtype) := by rw [hEq]; exact ⟨x,rfl⟩
    obtain ⟨u,hu⟩ := H
    have hz : C (x-(u:A)) y=0 := by
      rw [map_sub,LinearMap.sub_apply,show C (u:A) y=C x y from DFunLike.congr_fun hu y,sub_self]
    have hp := (paired_zeros g (x-(u:A)) y).mp hz
    rw [hsub,sub_eq_zero] at hp
    rw [hp]
    exact Submodule.subset_span ⟨u,u.2,y,rfl⟩

#print axioms same_actual_first_support_preserves_primed_gram_span

/-- The enlarged inner comparison also closes when the actual PPT
matrix has a product expansion of length at most n+1. No birank
equality for arbitrary separable states is inferred. -/
theorem product_expansion_inner_rank_correction_zero
    {A B E E' I₀ I J K L : Type} [Fintype I₀] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I₀ ℂ A) (b : Basis J ℂ B) (X₀ : Matrix (I₀×J) (I₀×J) ℂ)
    (hX₀ : X₀=actualGramMatrix (fun p : I₀×J => C (a p.1) (b p.2)))
    (hOldRank : Module.finrank ℂ B<Module.finrank ℂ (LinearMap.range X₀.mulVecLin))
    (X : Matrix (I×J) (I×J) ℂ) (p : L → I → ℂ) (q : L → J → ℂ)
    (prodExp : X=∑ l, productRowGram (p l) (q l))
    (hLength : Fintype.card L≤Module.finrank ℂ B+1)
    (correction : Matrix K K ℂ)
    (hCorrection : Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin) =
      Module.finrank ℂ (LinearMap.range (partialFirst X₀).mulVecLin)+
      Module.finrank ℂ (LinearMap.range correction.mulVecLin)) :
    Module.finrank ℂ (LinearMap.range correction.mulVecLin)=0 := by
  have hold := actual_rank_above_second_forces_partial_rank_above_second C Cp g fullA fullB a b X₀ hX₀ hOldRank
  have hnew : Module.finrank ℂ (LinearMap.range (partialFirst X).mulVecLin)≤Fintype.card L := by
    rw [prodExp]
    exact product_row_gram_sum_partial_rank_le_card p q
  omega

#print axioms product_expansion_inner_rank_correction_zero

end PPTRank
