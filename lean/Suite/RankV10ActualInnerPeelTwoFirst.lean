import Suite.RankV10ActualInnerPeelFirstSupport

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2400000

section
variable {A B E E' : Type}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

theorem positive_actual_surplus_forces_two_first_rows
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (hs : 0<surplus C U) :
    2≤Module.finrank ℂ (LinearMap.range (C.comp U.subtype)) := by
  classical
  let R := LinearMap.range (C.comp U.subtype)
  let F := C.comp U.subtype
  by_contra! hSmall
  have he : R≠⊥ := by
    intro he
    have hG : gramSpan C U ⊤=⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      rintro x ⟨a,ha,b,_,rfl⟩
      have H : C a ∈ R := ⟨⟨a,ha⟩,rfl⟩
      rw [he,Submodule.mem_bot] at H
      rw [H,LinearMap.zero_apply]
      exact Submodule.zero_mem _
    unfold surplus at hs
    rw [hG,finrank_bot] at hs
    omega
  have hr : Module.finrank ℂ R=1 := by
    have hpos : 0 < Module.finrank ℂ R := Nat.pos_of_ne_zero (fun hf=>he (Submodule.finrank_eq_zero.mp hf))
    change Module.finrank ℂ R<2 at hSmall
    omega
  obtain ⟨l,hlR,hl⟩ := (Submodule.ne_bot_iff _).mp he
  let v : R := ⟨l,hlR⟩
  have hv : v≠0 := fun h=>hl (congrArg Subtype.val h)
  obtain ⟨a₀,ha₀⟩ := hlR
  have hGen (a : A) (ha : a ∈ U) : ∃ t : ℂ, t • C (a₀:A)=C a := by
    have hw : C a ∈ R := ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hr ⟨C a,hw⟩
    have H : t • l=C a := congrArg Subtype.val ht
    change C (a₀:A)=l at ha₀
    exact ⟨t,ha₀.symm ▸ H⟩
  have hK : zeroFiber C U = LinearMap.ker (C (a₀:A)) := by
    ext b
    constructor
    · intro hb
      exact mem_zeroFiber.mp hb a₀ a₀.property
    · intro hb
      apply mem_zeroFiber.mpr
      intro a ha
      obtain ⟨t,ht⟩ := hGen a ha
      change C (a₀:A) b=0 at hb
      rw [←ht,LinearMap.smul_apply,hb,smul_zero]
  have hG : gramSpan C U ⊤ = LinearMap.range (C (a₀:A)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a,ha,b,_,rfl⟩
      obtain ⟨t,ht⟩ := hGen a ha
      exact ⟨t • b,by rw [map_smul,←ht,LinearMap.smul_apply]⟩
    · rintro x ⟨b,rfl⟩
      exact Submodule.subset_span ⟨a₀,a₀.property,b,Submodule.mem_top,rfl⟩
  unfold surplus localRankB at hs
  rw [hG,hK] at hs
  have hDim := (C (a₀:A)).finrank_range_add_finrank_ker
  omega

/-- Exact two-first branch of four-core-two, including why the old
retained first support cannot have dimension zero or one. -/
theorem actual_inner_peeled_first_rank_le_two_preserves_primed_span
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (P : ActualPureSecondPeeling C) (U : Submodule ℂ A)
    (Cp : A→B→ₗ[ℂ] E') (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (hOld : gramSpan C U ⊤=gramSpan C ⊤ ⊤)
    (hSur : Module.finrank ℂ B < Module.finrank ℂ (gramSpan C U ⊤))
    (hTwo : Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' P.retained).comp C))≤2) :
    primedOldSpan (fun a b=>Cp a b) U=primedOldSpan (fun a b=>Cp a b) ⊤ := by
  let D := (LinearMap.domRestrict' P.retained).comp C
  have hS : 0<surplus D U := by
    change 0<surplus ((LinearMap.domRestrict' P.retained).comp C) U
    rw [P.preserve]
    unfold surplus localRankB
    omega
  have hL := positive_actual_surplus_forces_two_first_rows D U hS
  have hM : Module.finrank ℂ (LinearMap.range (D.comp U.subtype))≤Module.finrank ℂ (LinearMap.range D) :=
    Submodule.finrank_mono (by rintro x ⟨u,rfl⟩; exact ⟨u,rfl⟩)
  have hEq : Module.finrank ℂ (LinearMap.range (D.comp U.subtype))=Module.finrank ℂ (LinearMap.range D) := by
    change Module.finrank ℂ (LinearMap.range D)≤2 at hTwo
    omega
  exact actual_inner_peel_two_first_preserves_primed_span C P U Cp g hOld hEq

end
end PPTRank

#print axioms PPTRank.positive_actual_surplus_forces_two_first_rows
#print axioms PPTRank.actual_inner_peeled_first_rank_le_two_preserves_primed_span
