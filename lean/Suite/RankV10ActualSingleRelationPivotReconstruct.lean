import Suite.RankV10ActualSingleRelationPivotMixed
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1800000

/-- All actual compensated pivot vectors reconstruct any vector in
the source hyperplane. No extra coordinate in the virtual space is
being chosen by this identity. -/
theorem actual_one_relation_pivot_reconstruct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (k : ι) (hk : k∈I)
    (x : actualPureOneRelationSpace I) :
    x=∑ j,(x:ι→ℂ) j • actualPureOneRelationPivotVector I k j hk := by
  classical
  have hzero : ∑ j∈I,(x:ι→ℂ) j=0 := by
    have H := LinearMap.mem_ker.mp x.2
    simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using H
  apply Subtype.ext
  funext i
  rw [Submodule.coe_sum,Finset.sum_apply]
  change ((x:ι→ℂ) i)=∑ j,(x:ι→ℂ) j*
    ((oneRelationUnitVector j-((if j∈I then 1 else 0:ℂ) • oneRelationUnitVector k)) i)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  have hfirst : (∑ j,(x:ι→ℂ) j * (oneRelationUnitVector j) i)=(x:ι→ℂ) i := by
    simp [oneRelationUnitVector,Pi.single_apply,eq_comm]
  rw [hfirst]
  suffices H : ∑ j,(x:ι→ℂ) j*((if j∈I then 1 else 0:ℂ)*(oneRelationUnitVector k) i)=0 by
    rw [H,sub_zero]
  by_cases H : i=k
  · subst i
    simp only [oneRelationUnitVector,Pi.single_eq_same,mul_one,mul_ite,mul_zero]
    rw [←Finset.sum_filter]
    simpa using hzero
  · simp [oneRelationUnitVector,Pi.single_apply,H,Ne.symm H]

/-- If a true row annihilates all outside-group compensated directions
then it factors through the literal group coordinate projection. -/
theorem actual_one_relation_group_zero_on_projected_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I G : Finset ι) (k : ι) (hk : k∈I)
    (r : actualPureOneRelationSpace I→ₗ[ℂ] ℂ)
    (outside : ∀ j,j∉G → r (actualPureOneRelationPivotVector I k j hk)=0)
    (x : actualPureOneRelationSpace I) (kernel : ∀ i∈G,(x:ι→ℂ) i=0) :
    r x=0 := by
  conv_lhs => rw [actual_one_relation_pivot_reconstruct I k hk x]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  by_cases H : j∈G
  · rw [kernel j H,zero_mul]
  · rw [outside j H,mul_zero]

#print axioms actual_one_relation_pivot_reconstruct
#print axioms actual_one_relation_group_zero_on_projected_kernel
end PPTRank
