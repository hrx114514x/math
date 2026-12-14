import Suite.RankV10ActualOneRelationVirtualCountPays
namespace PPTRank
set_option maxHeartbeats 1200000

theorem actual_full_old_first_dimension_le_proportional_group_count
    {U I J : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [Fintype J]
    (α : I→U→ₗ[ℂ] ℂ) (rep : J→U→ₗ[ℂ] ℂ)
    (covers : ∀ i,∃ j,∃ c:ℂ,α i=c • rep j)
    (full : ∀ u,(∀ i,α i u=0)→u=0) :
    Module.finrank ℂ U≤Fintype.card J := by
  let F : U→ₗ[ℂ](J→ℂ) := LinearMap.pi rep
  have ker : LinearMap.ker F=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hu' : F u=0 := hu
    apply full
    intro i
    obtain ⟨j,c,hc⟩ := covers i
    have z : rep j u=0 := congrFun hu' j
    rw [hc,LinearMap.smul_apply,z,smul_zero]
  have H := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp ker)
  rwa [Module.finrank_fintype_fun_eq_card] at H

theorem actual_surplus_one_dimension_from_virtual_group_count
    {U J : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [Fintype J] (d : ℕ) (h : Fintype.card J+1≤d+1)
    {I : Type*} (α : I→U→ₗ[ℂ] ℂ) (rep : J→U→ₗ[ℂ] ℂ)
    (covers : ∀ i,∃ j,∃ c:ℂ,α i=c • rep j)
    (full : ∀ u,(∀ i,α i u=0)→u=0) :
    Module.finrank ℂ U≤d := by
  have H := actual_full_old_first_dimension_le_proportional_group_count α rep covers full
  omega

#print axioms actual_full_old_first_dimension_le_proportional_group_count
#print axioms actual_surplus_one_dimension_from_virtual_group_count
end PPTRank
