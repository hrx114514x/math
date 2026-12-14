import Suite.RankV10ActualSingleRelationVirtualGroupMatrix
namespace PPTRank
open scoped Matrix
set_option maxHeartbeats 1100000

noncomputable def actualOneRelationVirtualGroupFamily
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℂ A]
    (I G : Finset ι) (k : ι) (hk : k∈I)
    (D : A→ₗ[ℂ] actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ)) :
    A→ₗ[ℂ] Matrix {i // i∈G} {i // i∈G} ℂ where
  toFun a := actualOneRelationVirtualGroupMatrix I G k hk (D a)
  map_add' a b := by
    ext i j
    simp [actualOneRelationVirtualGroupMatrix,LinearMap.toMatrix'_apply]
  map_smul' c a := by
    ext i j
    simp [actualOneRelationVirtualGroupMatrix,LinearMap.toMatrix'_apply]

theorem actual_one_relation_matrix_mulVec_is_original_group_section
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I G : Finset ι) (k : ι) (hk : k∈I)
    (D : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (v : {i // i∈G}→ℂ) (j : {i // i∈G}) :
    (actualOneRelationVirtualGroupMatrix I G k hk D *ᵥ v) j=
      D (actualOneRelationGroupSection I G k hk v) j := by
  rw [← Matrix.toLin'_apply,actualOneRelationVirtualGroupMatrix,Matrix.toLin'_toMatrix']
  rfl

theorem actual_one_relation_virtual_matrix_at_identity_direction
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℂ A]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hkG : k∉G)
    (D : A→ₗ[ℂ] actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (a : A) (ha : ∀ w : actualPureOneRelationSpace I,∀ j∈G,D a w j=(w:ι→ℂ) j) :
    actualOneRelationVirtualGroupFamily I G k hk D a=1 := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext j
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.one_mulVec]
  change (actualOneRelationVirtualGroupMatrix I G k hk (D a) *ᵥ v) j=v j
  rw [actual_one_relation_matrix_mulVec_is_original_group_section,ha _ j j.property]
  exact actual_one_relation_group_section_inside I G k hk hkG v j

#print axioms actualOneRelationVirtualGroupFamily
#print axioms actual_one_relation_matrix_mulVec_is_original_group_section
#print axioms actual_one_relation_virtual_matrix_at_identity_direction
end PPTRank
