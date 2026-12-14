import Suite.RankV10ProductZeroDifferential
namespace PPTRank
open scoped InnerProductSpace

/-- The genuine projective chart kernel is complementary to the
normalized pivot line, not a newly assumed tangent coordinate space. -/
theorem normalized_projective_chart_kernel_complements_pivot
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (l : A→ₗ[ℂ] ℂ) (x : A) (hx : l x=1) :
    IsCompl (Submodule.span ℂ {x}) (LinearMap.ker l) := by
  apply isCompl_iff.mpr
  constructor
  · apply Submodule.disjoint_def.mpr
    intro z hz hk
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    change l (c • x)=0 at hk
    rw [map_smul,hx,smul_eq_mul,mul_one] at hk
    rw [hk,zero_smul]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro z _
    rw [Submodule.mem_sup]
    refine ⟨l z • x,Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),z-l z • x,?_,?_⟩
    · change l (z-l z • x)=0
      rw [map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]
    · abel

/-- The vertical tangent slice is the genuine second kernel intersected
with the projective affine chart. Its complement in that chart is
transverse to the original second zero fiber, giving the actual split
used to form normal coordinates. -/
theorem chosen_projective_chart_vertical_tangent_and_normal_split
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (l : B→ₗ[ℂ] ℂ) (y : B) (hy : l y=1)
    (K : Submodule ℂ B) (hyK : y∈K) :
    ∃ L N : Submodule ℂ B,L=K⊓LinearMap.ker l ∧
      L⊔N=LinearMap.ker l ∧ Disjoint N K ∧ Disjoint L N := by
  classical
  let Q := LinearMap.ker l
  let L := K.comap Q.subtype
  obtain ⟨N,hN⟩ := Submodule.exists_isCompl L
  let U := L.map Q.subtype
  let V := N.map Q.subtype
  have hL : U=K⊓Q := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨ha,a.2⟩
    · intro hz
      exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩
  have hTop : U⊔V=Q := by
    change L.map Q.subtype⊔N.map Q.subtype=Q
    rw [←Submodule.map_sup,hN.sup_eq_top,Submodule.map_top,Submodule.range_subtype]
  have hV : Disjoint V K := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,hv,rfl⟩ hvK
    have H : v∈L := hvK
    exact congrArg Subtype.val ((Submodule.disjoint_def.mp hN.disjoint) v H hv)
  refine ⟨U,V,hL,hTop,hV,?_⟩
  exact hV.symm.mono_left (show U≤K from hL.le.trans inf_le_left)

#print axioms normalized_projective_chart_kernel_complements_pivot
#print axioms chosen_projective_chart_vertical_tangent_and_normal_split
end PPTRank
