import Suite.RankV10ActualSingleRelationBlockRestriction
namespace PPTRank
open scoped Matrix
set_option maxHeartbeats 1400000

theorem actual_one_relation_group_family_represents_old_coordinates_at_old_space
    {ι A U : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup U] [Module ℂ U]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hkG : k∉G)
    (cov : ι→U→ₗ[ℂ] ℂ) (hnz : ∀ i,cov i≠0)
    (third : ∀ i j,∃ l∈I,cov l∉Submodule.span ℂ ({cov i,cov j}:Set (U→ₗ[ℂ] ℂ)))
    (group : ∀ i∈G,∀ j,j∈G↔∃ c:ℂ,cov i=c • cov j)
    (D : A→ₗ[ℂ] actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (Dp : A→actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ a (x y : actualPureOneRelationSpace I),
      (∑ i,(star ((x:ι→ℂ) i)*Dp a y i) • cov i)=
      ∑ i,(star (D a x i)*(y:ι→ℂ) i) • cov i)
    (a₀ : U) (aG : ∀ j∈G,cov j a₀=1) (ak : cov k a₀=0)
    (a : A) (w : actualPureOneRelationSpace I) (j : {i // i∈G}) :
    let M := actualOneRelationVirtualGroupFamily I G k hk D a
    let wG : {i // i∈G}→ℂ := fun q=>(w:ι→ℂ) q
    (M *ᵥ wG) j=D a w j ∧ (Mᴴ *ᵥ wG) j=Dp a w j := by
  intro M wG
  have hCp := actual_one_relation_virtual_group_matrix_is_adjoint
    I G k hk hkG cov (D a) (Dp a) (mixed a) a₀ aG ak
  change actualOneRelationVirtualGroupMatrix I G k hk (Dp a)=Mᴴ at hCp
  have H := actual_one_relation_group_completion_agrees_on_hyperplane
    I G k hk hkG cov hnz third group (D a) (Dp a) (mixed a) w j j.property
  change (actualOneRelationVirtualGroupMatrix I G k hk (D a) *ᵥ wG) j=D a w j ∧
    (Mᴴ *ᵥ wG) j=Dp a w j
  rw [← hCp,actual_one_relation_matrix_mulVec_is_original_group_section,
    actual_one_relation_matrix_mulVec_is_original_group_section]
  exact H


#print axioms actual_one_relation_group_family_represents_old_coordinates_at_old_space
end PPTRank
