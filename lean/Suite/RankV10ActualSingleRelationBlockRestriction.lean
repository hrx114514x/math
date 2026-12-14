import Suite.RankV10ActualSingleRelationMatrixFamily
namespace PPTRank
open scoped Matrix
set_option maxHeartbeats 1400000

noncomputable def actualOneRelationGroupRestriction
    {ι : Type*} [Fintype ι] (I G : Finset ι) :
    actualPureOneRelationSpace I→ₗ[ℂ] EuclideanSpace ℂ {i // i∈G} :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi (fun i : {i // i∈G} => (LinearMap.proj i.1).comp (actualPureOneRelationSpace I).subtype))

theorem actual_one_relation_group_restriction_surjective
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hkG : k∉G) :
    Function.Surjective (actualOneRelationGroupRestriction I G) := by
  intro v
  let w := (WithLp.equiv 2 _).toFun v
  refine ⟨actualOneRelationGroupSection I G k hk w,?_⟩
  change (WithLp.linearEquiv 2 ℂ _).symm (fun i : {i // i∈G}=>
    (actualOneRelationGroupSection I G k hk w : ι→ℂ) i)=v
  apply (WithLp.linearEquiv 2 ℂ _).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  exact actual_one_relation_group_section_inside I G k hk hkG w j

theorem actual_one_relation_group_family_represents_old_coordinates
    {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hkG : k∉G)
    (cov : ι→A→ₗ[ℂ] ℂ) (hnz : ∀ i,cov i≠0)
    (third : ∀ i j,∃ l∈I,cov l∉Submodule.span ℂ ({cov i,cov j}:Set (A→ₗ[ℂ] ℂ)))
    (group : ∀ i∈G,∀ j,j∈G↔∃ c:ℂ,cov i=c • cov j)
    (D : A→ₗ[ℂ] actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (Dp : A→actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ a (x y : actualPureOneRelationSpace I),
      (∑ i,(star ((x:ι→ℂ) i)*Dp a y i) • cov i)=
      ∑ i,(star (D a x i)*(y:ι→ℂ) i) • cov i)
    (a₀ : A) (aG : ∀ j∈G,cov j a₀=1) (ak : cov k a₀=0)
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

#print axioms actual_one_relation_group_restriction_surjective
#print axioms actual_one_relation_group_family_represents_old_coordinates
end PPTRank
