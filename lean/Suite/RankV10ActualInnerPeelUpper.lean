import Suite.RankV10ActualInnerPeelCommonRank
import Suite.RankV10ActualInnerPeelShape
import Suite.RankV10ActualPrimedBasisRank

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 3000000

section
variable {A B E E' : Type}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- The substantial old lower bound on the genuine retained core.
It uses the old two-dimensional first support and the positive
actual surplus, not a separately supplied primed rank hypothesis. -/
theorem actual_inner_peeled_old_primed_rank_gt_second
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hFull : ∀ b : B,(∀ a : U,C a b=0)→b=0)
    (hRank : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1)
    (hU : Module.finrank ℂ U=2) :
    Module.finrank ℂ P.retained <
      Module.finrank ℂ (primedOldSpan (fun a (b : P.retained)=>Cp a b) U) := by
  classical
  let D := (LinearMap.domRestrict' P.retained).comp C
  let F := D.comp U.subtype
  let Fp (a : U) := ((LinearMap.domRestrict' P.retained) (Cp a))
  have G : CrossGram (fun a b=>F a b) (fun a b=>Fp a b) := fun a a' b b'=>g a a' b b'
  have hFA : ∀ a : U,(∀ b : P.retained,F a b=0)→a=0 :=
    actual_inner_peel_old_two_remains_full_first C P U hOld hRank hU
  have hFB : ∀ b : P.retained,(∀ a : U,F a b=0)→b=0 := by
    intro b hb
    apply Subtype.ext
    exact hFull b hb
  obtain ⟨_,hD⟩ := actual_inner_peel_retains_full_second_and_rank_one_surplus C P U hOld hFull hRank U le_rfl
  have hF : gramSpan F ⊤ ⊤=gramSpan D U ⊤ := by
    unfold gramSpan
    congr 1
    ext z
    constructor
    · rintro ⟨a,_,b,_,rfl⟩
      exact ⟨a,a.property,b,Submodule.mem_top,rfl⟩
    · rintro ⟨a,ha,b,_,rfl⟩
      exact ⟨⟨a,ha⟩,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  have hFP : primedOldSpan (fun a b=>Fp a b) ⊤=
      primedOldSpan (fun a (b : P.retained)=>Cp a b) U := by
    unfold primedOldSpan
    congr 1
    ext z
    constructor
    · rintro ⟨a,_,b,rfl⟩
      exact ⟨a,a.property,b,rfl⟩
    · rintro ⟨a,ha,b,rfl⟩
      exact ⟨⟨a,ha⟩,Submodule.mem_top,b,rfl⟩
  let a := Module.finBasis ℂ U
  let b := Module.finBasis ℂ P.retained
  let X := actualGramMatrix (fun p : Fin (Module.finrank ℂ U)×Fin (Module.finrank ℂ P.retained) =>
    F (a p.1) (b p.2))
  have hX : Module.finrank ℂ P.retained < Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
    unfold X
    rw [matrix_gram_range_finrank_eq_column_span,←gramSpan_top_eq_basis_rectangle_span F a b,hF]
    change Module.finrank ℂ (gramSpan D U ⊤)=Module.finrank ℂ P.retained+1 at hD
    omega
  have hLower := actual_rank_above_second_forces_partial_rank_above_second
    F Fp G hFA hFB a b X rfl hX
  unfold X at hLower
  rw [actual_partial_matrix_rank_eq_primed_span F Fp G a b,hFP] at hLower
  exact hLower

/-- Actual comparison after lifting a verified retained upper bound.
The old retained lower bound and the common pure rank are both
derived from the same genuine peeling packet. -/
theorem actual_inner_peel_three_comparison_of_retained_upper
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hFull : ∀ b : B,(∀ a : U,C a b=0)→b=0)
    (hRank : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1)
    (hU : Module.finrank ℂ U=2)
    (hUpper : Module.finrank ℂ (primedOldSpan (fun a (b : P.retained)=>Cp a b) ⊤)≤
      Module.finrank ℂ P.retained+1) :
    Module.finrank ℂ (primedOldSpan (fun a b=>Cp a b) ⊤)≤
      Module.finrank ℂ (primedOldSpan (fun a b=>Cp a b) U) := by
  have hLower := actual_inner_peeled_old_primed_rank_gt_second C P U Cp g hOld hFull hRank hU
  have hAdd := actual_inner_primed_peel_exact_common_rank C P U Cp g hOld
  rw [hAdd ⊤ le_top,hAdd U le_rfl]
  omega

end
end PPTRank

#print axioms PPTRank.actual_inner_peeled_old_primed_rank_gt_second
#print axioms PPTRank.actual_inner_peel_three_comparison_of_retained_upper
