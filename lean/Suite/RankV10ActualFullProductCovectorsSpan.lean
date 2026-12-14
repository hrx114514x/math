import Suite.RankV10ActualCoreExternalLedger
namespace PPTRank
set_option maxHeartbeats 1200000

theorem actual_first_product_covectors_span_of_full_support
    {U ι : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (l : ι→U→ₗ[ℂ] ℂ) (full : ∀ u,(∀ i,l i u=0)→u=0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range l))=Module.finrank ℂ U := by
  let S := Submodule.span ℂ (Set.range l)
  have H : S.dualCoannihilator=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply full
    intro i
    exact ((Submodule.mem_dualCoannihilator u).mp hu) (l i)
      (Submodule.subset_span (Set.mem_range_self i))
  have hh := Subspace.finrank_add_finrank_dualCoannihilator_eq S
  rw [H,finrank_bot,add_zero] at hh
  exact hh

theorem actual_first_core_product_covectors_pullback_preserves_span_dimension
    {T U ι : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (l : ι→T→ₗ[ℂ] ℂ) (full : ∀ t,(∀ i,l i t=0)→t=0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i=>(l i).comp f)))=Module.finrank ℂ T := by
  let S := Submodule.span ℂ (Set.range l)
  let F : (T→ₗ[ℂ]ℂ)→ₗ[ℂ](U→ₗ[ℂ]ℂ) := f.dualMap
  have hF : Function.Injective F := by
    intro x y H
    ext t
    obtain ⟨u,rfl⟩ := hf t
    exact LinearMap.congr_fun H u
  have hS : S.map F=Submodule.span ℂ (Set.range (fun i=>(l i).comp f)) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨l i,⟨i,rfl⟩,rfl⟩
  rw [←hS,←(Submodule.equivMapOfInjective F hF S).finrank_eq]
  exact actual_first_product_covectors_span_of_full_support l full

#print axioms actual_first_product_covectors_span_of_full_support
#print axioms actual_first_core_product_covectors_pullback_preserves_span_dimension
end PPTRank
