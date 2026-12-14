import Suite.RankV10ActualGroupedTwoCoreFinalSplit
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2500000

/-- Actual restricted first support is the exact represented
first rank; an old first dimension greater than that rank gives a
specific nonzero vector killed on the retained inner section. -/
theorem actual_inner_effective_first_range_and_block_witnesses
    {A B E F : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A) (Q : Submodule ℂ B)
    (p : U→ₗ[ℂ] F) (s : F→ₗ[ℂ] U) (hs : ∀ f,p (s f)=f)
    (factor : ∀ (u : U) (q : Q),C u q=C (s (p u)) q)
    (full : ∀ f,(∀ q : Q,C (s f) q=0)→f=0)
    (r : Module.finrank ℂ F=2) (big : 2<Module.finrank ℂ U) :
    Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' Q).comp (C.comp U.subtype)))=2 ∧
      (∃ q : Q,q≠0) ∧ (∃ u : U,u≠0∧∀ q : Q,C u q=0) := by
  classical
  let L := (LinearMap.domRestrict' Q).comp (C.comp U.subtype)
  let G := L.comp s
  have Gq (f : F) (q : Q) : G f q=C (s f) q := rfl
  have eq (u : U) : L u=G (p u) := LinearMap.ext (factor u)
  have Ginj : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro f hf
    apply full f
    intro q
    exact DFunLike.congr_fun hf q
  have hR : LinearMap.range L=LinearMap.range G := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨p u,(eq u).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨s x,rfl⟩
  refine ⟨by change Module.finrank ℂ (LinearMap.range L)=2;rw [hR,LinearMap.finrank_range_of_inj Ginj,r],?_,?_⟩
  · obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0<Module.finrank ℂ F by omega)
    have H : ∃ q : Q,C (s w) q≠0 := by
      by_contra! h
      exact hw (full w h)
    obtain ⟨q,hq⟩ := H
    refine ⟨q,?_⟩
    intro z
    exact hq (by rw [z]; simp)
  · have hp : Function.Surjective p := fun x=>⟨s x,hs x⟩
    have eqD := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top,r] at eqD
    obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0<Module.finrank ℂ (LinearMap.ker p) by omega)
    refine ⟨w,fun h=>hw (Subtype.ext h),?_⟩
    intro q
    rw [factor,LinearMap.mem_ker.mp w.property,map_zero]
    simp

end PPTRank

#print axioms PPTRank.actual_inner_effective_first_range_and_block_witnesses

