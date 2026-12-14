import Suite.RankV10ActualInnerPeelTwoFirst

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2300000

section
variable {A B E : Type}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem actual_inner_peel_retains_full_second_and_rank_one_surplus
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hFull : ∀ b : B,(∀ a : U,C a b=0)→b=0)
    (hRank : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1) :
    let D := (LinearMap.domRestrict' P.retained).comp C
    ∀ W : Submodule ℂ A, U≤W →
      zeroFiber D W=⊥ ∧
      Module.finrank ℂ (gramSpan D W ⊤)=Module.finrank ℂ P.retained+1 := by
  intro D W hUW
  have hW : gramSpan C W ⊤=gramSpan C U ⊤ := by
    refine le_antisymm ?_ (gramSpan_mono C hUW le_rfl)
    rw [hOld]
    exact gramSpan_mono C le_top le_rfl
  have hF : zeroFiber C W=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact hFull b (fun a=>mem_zeroFiber.mp hb a (hUW a.property))
  have hD : zeroFiber D W=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change (b:B)=0
    exact hFull b (fun a=>mem_zeroFiber.mp hb a (hUW a.property))
  have hSC : surplus C W=1 := by
    unfold surplus localRankB
    rw [hF,hW,hRank,finrank_bot,Nat.sub_zero]
    omega
  have hS : surplus D W=1 := (P.preserve W).trans hSC
  unfold surplus localRankB at hS
  rw [hD,finrank_bot,Nat.sub_zero] at hS
  exact ⟨hD,by omega⟩

/-- In the actual old first dimension two, the retained old block
continues to have full first support, as well as full second support. -/
theorem actual_inner_peel_old_two_remains_full_first
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hRank : Module.finrank ℂ (gramSpan C U ⊤)=Module.finrank ℂ B+1)
    (hU : Module.finrank ℂ U=2) :
    ∀ a : U,(∀ b : P.retained,C a b=0)→a=0 := by
  let D := (LinearMap.domRestrict' P.retained).comp C
  have hS : 0<surplus D U := by
    change 0<surplus ((LinearMap.domRestrict' P.retained).comp C) U
    rw [P.preserve]
    unfold surplus localRankB
    omega
  have hL := positive_actual_surplus_forces_two_first_rows D U hS
  have hDim := (D.comp U.subtype).finrank_range_add_finrank_ker
  have hk : Module.finrank ℂ (LinearMap.ker (D.comp U.subtype))=0 := by omega
  have hK : LinearMap.ker (D.comp U.subtype)=⊥ := Submodule.finrank_eq_zero.mp hk
  intro a ha
  have H : a∈LinearMap.ker (D.comp U.subtype) := LinearMap.mem_ker.mpr (LinearMap.ext ha)
  rw [hK,Submodule.mem_bot] at H
  exact H

end
end PPTRank

#print axioms PPTRank.actual_inner_peel_retains_full_second_and_rank_one_surplus
#print axioms PPTRank.actual_inner_peel_old_two_remains_full_first
