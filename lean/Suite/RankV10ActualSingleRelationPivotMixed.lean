import Suite.RankV10ActualSingleRelationMixedCoefficients
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2300000

/-- Genuine second-coordinate hyperplane of the old one-dependence
expansion. Only the retained core labels participate in the relation. -/
noncomputable def actualPureOneRelationSpace {ι : Type*} [Fintype ι]
    (I : Finset ι) : Submodule ℂ (ι→ℂ) :=
  LinearMap.ker (∑ i∈I,LinearMap.proj i)

noncomputable def oneRelationUnitVector {ι : Type*} [DecidableEq ι] (j : ι) : ι→ℂ :=
  Pi.single j 1

noncomputable def actualPureOneRelationPivotVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (k j : ι) (hk : k∈I) : actualPureOneRelationSpace I :=
  ⟨oneRelationUnitVector j - (if j∈I then 1 else 0 : ℂ) • oneRelationUnitVector k,by
    apply LinearMap.mem_ker.mpr
    simp only [LinearMap.sum_apply,LinearMap.proj_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    have h (j : ι) : ∑ z∈I, (oneRelationUnitVector j) z=if j∈I then 1 else 0 := by
      simp [oneRelationUnitVector,Pi.single_apply,eq_comm]
    rw [h,h,if_pos hk,mul_one,sub_self]⟩

theorem actual_one_relation_pivot_vector_smul_sum
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V]
    (I : Finset ι) (k j : ι) (hk : k∈I) (cov : ι→V) (f : ι→ℂ) :
    (∑ i, ((actualPureOneRelationPivotVector I k j hk : ι→ℂ) i*f i) • cov i)=
      (f j) • cov j-(if j∈I then 1 else 0 : ℂ) • ((f k) • cov k) := by
  classical
  change (∑ i,((oneRelationUnitVector j-((if j∈I then 1 else 0 : ℂ) • oneRelationUnitVector k)) i*f i) • cov i)=_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sub_smul,Finset.sum_sub_distrib,mul_assoc]
  congr 1 <;> simp [oneRelationUnitVector,Pi.single_apply,eq_comm,smul_smul]

theorem actual_one_relation_pivot_vector_real
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (k j : ι) (hk : k∈I)
    (i : ι) :
    star ((actualPureOneRelationPivotVector I k j hk : ι→ℂ) i)=
      (actualPureOneRelationPivotVector I k j hk : ι→ℂ) i := by
  change star ((oneRelationUnitVector j-((if j∈I then 1 else 0 : ℂ) • oneRelationUnitVector k)) i)=
    (oneRelationUnitVector j-((if j∈I then 1 else 0 : ℂ) • oneRelationUnitVector k)) i
  have hReal (z : ι) : star (oneRelationUnitVector z i)=oneRelationUnitVector z i := by
    by_cases h : z=i <;> simp [oneRelationUnitVector,Pi.single_apply,h,eq_comm]
  by_cases H : j∈I
  · rw [if_pos H,one_smul,Pi.sub_apply,star_sub,hReal,hReal]
  · rw [if_neg H,zero_smul,sub_zero,hReal]

/-- The actual mixed identity evaluated on two pivot-compensated columns.
Its independent coefficient gives the original (not virtual extension)
row's vanishing on that vector. -/
theorem actual_one_relation_independent_pivot_mixed_vanish
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V]
    (I : Finset ι) (cov : ι→V)
    (D Dp : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • cov i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • cov i)
    (i j k : ι) (hk : k∈I)
    (hi : cov i≠0) (hj : cov j≠0)
    (hij : ¬∃ c : ℂ,cov i=c • cov j)
    (hout : cov k∉Submodule.span ℂ ({cov i,cov j}:Set V)) :
    Dp (actualPureOneRelationPivotVector I k j hk) i=0 ∧
      D (actualPureOneRelationPivotVector I k i hk) j=0 := by
  classical
  let x := actualPureOneRelationPivotVector I k i hk
  let y := actualPureOneRelationPivotVector I k j hk
  have h := mixed x y
  simp_rw [show ∀ z,star ((x:ι→ℂ) z)=(x:ι→ℂ) z from
    actual_one_relation_pivot_vector_real I k i hk] at h
  have h1 := actual_one_relation_pivot_vector_smul_sum I k i hk cov (Dp y)
  have h2 := actual_one_relation_pivot_vector_smul_sum I k j hk cov (fun z => star (D x z))
  have hc : (∑ z,(star (D x z)*(y:ι→ℂ) z) • cov z)=
      (star (D x j)) • cov j-(if j∈I then 1 else 0:ℂ) • (star (D x k) • cov k) := by
    simpa only [mul_comm,y] using h2
  change (∑ z,((x:ι→ℂ) z*Dp y z) • cov z)=_ at h1
  rw [h1,hc,smul_smul,smul_smul,sub_eq_add_neg,sub_eq_add_neg,←neg_smul,←neg_smul] at h
  obtain ⟨hX,hY⟩ := actual_single_relation_mixed_three_coefficients_vanish
    (cov i) (cov j) (cov k) hi hj hij hout _ _ _ _ h
  exact ⟨hX,star_eq_zero.mp hY⟩

#print axioms actual_one_relation_independent_pivot_mixed_vanish
end PPTRank
