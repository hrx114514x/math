import Suite.RankV10ActualZeroSurplusTwoClasses
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical ComplexOrder
set_option maxHeartbeats 4500000
/-- The selected class-killing direction really has a 2-dimensional
second zero fiber when n=4. No assumption about the relative sizes
of the two genuine normalized pure groups is required. -/
theorem two_actual_groups_find_selected_fiber_dimension_two_in_four_columns
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A) (hU : Module.finrank ℂ U=2)
    (hB : Module.finrank ℂ B=4) (V : Submodule ℂ B) (hV : 0<Module.finrank ℂ V)
    (hUV : V=zeroFiber C U) (hs : surplus C U=0) (bounds : CompressedLocalRankBound C)
    (htwo : ∀ a : A,a≠0 → 2≤Module.finrank ℂ (LinearMap.range (C a)))
    (l₁ l₂ : U→ₗ[ℂ] ℂ) (T₁ T₂ : B→ₗ[ℂ] E)
    (fac : ∀ (u : U) b,C u b=l₁ u • T₁ b+l₂ u • T₂ b)
    (ort : ∀ b c,⟪T₁ b,T₂ c⟫_ℂ=0)
    (both : ∀ u : U,u≠0 → ¬(l₁ u=0 ∧ l₂ u=0)) :
    ∃ u : U, u≠0 ∧ Module.finrank ℂ (LinearMap.ker (C u))=2 ∧
      ∃ w : LinearMap.ker (C u),∃ z : U,C z w≠0 := by
  classical
  let L := l₁.prod l₂
  have lInj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u H
    apply Classical.byContradiction
    intro hu
    exact both u hu ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
  have lSurj : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L) ?_).mp lInj
    rw [Module.finrank_prod,Module.finrank_self,hU]
  obtain ⟨u,hu⟩ := lSurj (1,0)
  obtain ⟨d,hd⟩ := lSurj (0,1)
  have hu₁ : l₁ u=1 := congrArg Prod.fst hu
  have hu₂ : l₂ u=0 := congrArg Prod.snd hu
  have hd₁ : l₁ d=0 := congrArg Prod.fst hd
  have hd₂ : l₂ d=1 := congrArg Prod.snd hd
  have hu0 : u≠0 := fun H => by rw [H,map_zero] at hu₁; exact zero_ne_one hu₁
  have hd0 : d≠0 := fun H => by rw [H,map_zero] at hd₂; exact zero_ne_one hd₂
  have hv (b : B) : C u b=T₁ b := by rw [fac,hu₁,hu₂,one_smul,zero_smul,add_zero]
  have hdv (b : B) : C d b=T₂ b := by rw [fac,hd₁,hd₂,one_smul,zero_smul,zero_add]
  let R := LinearMap.range (C u)
  let S := gramSpan C U ⊤
  let K := LinearMap.ker (C u)
  have hl : R≤S := by
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨u,u.2,b,Submodule.mem_top,rfl⟩
  have hn : R≠S := by
    intro H
    have n : 2≤Module.finrank ℂ (LinearMap.range (C d)) := htwo d (fun H => hd0 (Subtype.ext H))
    have nt : ∃ b,C d b≠0 := by
      apply Classical.byContradiction
      intro no
      have H' : C d=0 := LinearMap.ext fun b => Classical.byContradiction fun hh => no ⟨b,hh⟩
      rw [H',LinearMap.range_zero,finrank_bot] at n
      omega
    obtain ⟨b,hb⟩ := nt
    have hbS : C d b∈S := Submodule.subset_span ⟨d,d.2,b,Submodule.mem_top,rfl⟩
    obtain ⟨b',h⟩ : C d b∈R := H.symm ▸ hbS
    have G := ort b' b
    rw [←hv,←hdv,h] at G
    exact hb (inner_self_eq_zero.mp G)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hn)
  have hS : Module.finrank ℂ S=Module.finrank ℂ B-Module.finrank ℂ V := by
    have H := local_rank_le_gram_rank bounds U
    unfold surplus localRankB at hs H
    rw [←hUV] at hs H
    change Module.finrank ℂ S-(Module.finrank ℂ B-Module.finrank ℂ V)=0 at hs
    change Module.finrank ℂ B-Module.finrank ℂ V≤Module.finrank ℂ S at H
    omega
  have hDimK := LinearMap.finrank_range_add_finrank_ker (C u)
  have hR2 : 2≤Module.finrank ℂ R := htwo u (fun H => hu0 (Subtype.ext H))
  change Module.finrank ℂ R+Module.finrank ℂ K=Module.finrank ℂ B at hDimK
  have hVlt : Module.finrank ℂ V<Module.finrank ℂ K := by omega
  have hk2 : Module.finrank ℂ K=2 := by omega
  have hVle : V≤K := by
    intro w hw
    have h0 : w∈zeroFiber C U := by simpa only [hUV] using hw
    change C u w=0
    exact mem_zeroFiber.mp h0 u u.2
  have hnot : ¬K≤V := fun hh => (not_le_of_gt hVlt) (Submodule.finrank_mono hh)
  obtain ⟨w,hwK,hwV⟩ := Set.not_subset.mp hnot
  have hhit : ∃ z : U,C z w≠0 := by
    apply Classical.byContradiction
    intro no
    apply hwV
    rw [hUV]
    apply mem_zeroFiber.mpr
    intro z hz
    exact Classical.byContradiction fun hh => no ⟨⟨z,hz⟩,hh⟩
  exact ⟨u,hu0,hk2,⟨w,hwK⟩,hhit⟩
#print axioms two_actual_groups_find_selected_fiber_dimension_two_in_four_columns
end PPTRank

