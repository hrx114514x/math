import Suite.RankV10ActualOldInnerTwoWholeProjection
import Suite.RankV10ActualInnerExternalBothProjections

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1600000

theorem actualOldInnerPrimedSpan_eq_groupSpan
    {A B E' : Type 0}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (Cp : A→B→ₗ[ℂ] E') (U : Submodule ℂ A) (Q : Submodule ℂ B) :
    actualOldInnerPrimedSpan Cp U Q=primedInnerGroupSpanOn Cp U Q := by
  unfold actualOldInnerPrimedSpan primedInnerGroupSpanOn
  congr 1
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,a.property,b,b.property,rfl⟩

theorem actual_old_inner_spans_ignore_unused_second_summand
    {A B E E' : Type 0}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (Q T : Submodule ℂ B) (hT : T≤Q) (hQ : Q≤T⊔zeroFiber C U) :
    gramSpan C U Q = gramSpan C U T ∧
      actualOldInnerPrimedSpan Cp U Q = actualOldInnerPrimedSpan Cp U T := by
  constructor
  · refine le_antisymm ?_ (gramSpan_mono C le_rfl hT)
    apply Submodule.span_le.mpr
    rintro x ⟨a,ha,b,hb,rfl⟩
    obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp (hQ hb)
    rw [map_add,mem_zeroFiber.mp hv a ha,add_zero]
    exact Submodule.subset_span ⟨a,ha,t,ht,rfl⟩
  · refine le_antisymm ?_ ?_
    · apply Submodule.span_le.mpr
      rintro x ⟨a,ha,b,hb,rfl⟩
      obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp (hQ hb)
      have hp := (paired_zeros g a v).mp (mem_zeroFiber.mp hv a ha)
      change Cp a (t+v) ∈ _
      rw [map_add,hp,add_zero]
      exact Submodule.subset_span ⟨a,ha,t,ht,rfl⟩
    · apply Submodule.span_mono
      rintro x ⟨a,ha,b,hb,rfl⟩
      exact ⟨a,ha,b,hT hb,rfl⟩

end PPTRank

#print axioms PPTRank.actual_old_inner_spans_ignore_unused_second_summand
