import Suite.RankV10ActualCoreExternalLedger
import Suite.RankV10ProductFreeStrictLocalRank
namespace PPTRank
set_option maxHeartbeats 1200000

/-- The actual effective first projection has a section whose range
sees every peeled pure functional.  There is no separate generic
core-complement hypothesis. -/
theorem actual_retained_core_has_section_seeing_all_pure_functionals
    {U T ι : Type} [Fintype ι]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (hT : 0<Module.finrank ℂ T) (l : ι→U→ₗ[ℂ] ℂ) (hn : ∀ i,l i≠0) :
    ∃ s : T→ₗ[ℂ] U,(∀ t,f (s t)=t) ∧ ∀ i,l i ∘ₗ s≠0 := by
  classical
  let W : Finset (Submodule ℂ U) :=
    insert (LinearMap.ker f) (Finset.univ.image (fun i => LinearMap.ker (l i)))
  have hProper (Z : Submodule ℂ U) (hz : Z∈W) : Z≠⊤ := by
    rcases Finset.mem_insert.mp hz with rfl|hh
    · intro H
      obtain ⟨t,ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hT
      obtain ⟨u,hu⟩ := hf t
      have hker : u∈LinearMap.ker f := H.symm ▸ Submodule.mem_top
      exact ht (hu ▸ LinearMap.mem_ker.mp hker)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
      exact fun H => hn i (LinearMap.ker_eq_top.mp H)
  obtain ⟨u₀,hu₀⟩ := exists_avoiding_finset_proper_complex_submodules W hProper
  have hu : f u₀≠0 := fun H => hu₀ (LinearMap.ker f) (Finset.mem_insert_self _ _) (LinearMap.mem_ker.mpr H)
  have hl (i : ι) : l i u₀≠0 := fun H => hu₀ (LinearMap.ker (l i))
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) H
  let b := Module.finBasis ℂ T
  obtain ⟨i,hi⟩ : ∃ i,b.coord i (f u₀)≠0 := by
    by_contra! H
    apply hu
    apply b.repr.injective
    change b.repr (f u₀)=b.repr 0
    ext i
    simp [←Basis.coord_apply,H i]
  let ell0 : T→ₗ[ℂ] ℂ := (b.coord i (f u₀))⁻¹ • b.coord i
  have hEll : ell0 (f u₀)=1 := inv_mul_cancel₀ hi
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  have hs' (t : T) : f (s t)=t := DFunLike.congr_fun hs t
  let δ := u₀-s (f u₀)
  have hδ : f δ=0 := by simp [δ,hs']
  let s' := s+ell0.smulRight δ
  have hsection (t : T) : f (s' t)=t := by simp [s',LinearMap.smulRight_apply,hs',hδ]
  have hbase : s' (f u₀)=u₀ := by
    simp [s',LinearMap.smulRight_apply,hEll,δ,add_sub_cancel_left]
  refine ⟨s',hsection,fun i H => hl i ?_⟩
  have HH := DFunLike.congr_fun H (f u₀)
  change l i (s' (f u₀))=0 at HH
  simpa [hbase] using HH

#print axioms actual_retained_core_has_section_seeing_all_pure_functionals
end PPTRank
