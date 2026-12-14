import Suite.RankV10ActualSingleRelationMixedRowsKill
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2300000

/-- A pivot outside a group gives a literal right inverse to reading
the group's true coordinates on the one-relation space. -/
noncomputable def actualOneRelationGroupSection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I G : Finset ι) (k : ι) (hk : k∈I) :
    ({i // i∈G}→ℂ)→ₗ[ℂ] actualPureOneRelationSpace I :=
  ∑ j : {i // i∈G}, (LinearMap.proj j).smulRight (actualPureOneRelationPivotVector I k j.1 hk)

theorem actual_one_relation_group_section_inside
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I G : Finset ι) (k : ι) (hk : k∈I) (hG : k∉G)
    (x : {i // i∈G}→ℂ) (i : {i // i∈G}) :
    (actualOneRelationGroupSection I G k hk x : ι→ℂ) i.1=x i := by
  classical
  have hIK : k≠i.1 := fun H => hG (H.symm ▸ i.2)
  unfold actualOneRelationGroupSection
  rw [LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  simp only [LinearMap.smulRight_apply,LinearMap.proj_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  have h (j : {j // j∈G}) : (actualPureOneRelationPivotVector I k j.1 hk:ι→ℂ) i.1=
      if j=i then 1 else 0 := by
    change (oneRelationUnitVector j.1-((if j.1∈I then 1 else 0:ℂ) • oneRelationUnitVector k)) i.1=_
    by_cases H : j=i
    · subst j
      by_cases h : i.1∈I <;> simp [h,oneRelationUnitVector,Pi.single_apply,hIK,eq_comm,Pi.sub_apply,Pi.smul_apply]
    · have H' : j.1≠i.1 := fun HH => H (Subtype.ext HH)
      by_cases h : j.1∈I <;> simp [h,oneRelationUnitVector,Pi.single_apply,hIK,H,H',eq_comm,Pi.sub_apply,Pi.smul_apply]
  simp [h]

theorem actual_one_relation_group_section_outside
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I G : Finset ι) (k : ι) (hk : k∈I)
    (x : {i // i∈G}→ℂ) (i : ι) (hi : i∉G) (hik : i≠k) :
    (actualOneRelationGroupSection I G k hk x : ι→ℂ) i=0 := by
  classical
  unfold actualOneRelationGroupSection
  rw [LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  simp only [LinearMap.smulRight_apply,LinearMap.proj_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  have Hj : j.1≠i := fun H => hi (H ▸ j.2)
  have H : (actualPureOneRelationPivotVector I k j.1 hk:ι→ℂ) i=0 := by
    change (oneRelationUnitVector j.1-((if j.1∈I then 1 else 0:ℂ) • oneRelationUnitVector k)) i=_
    by_cases h : j.1∈I <;> simp [h,oneRelationUnitVector,Pi.single_apply,Hj,hik,Ne.symm hik,eq_comm,Pi.sub_apply,Pi.smul_apply]
  rw [H,mul_zero]

/-- The two player row matrices induced on a virtual group are
actual adjoints. This uses the actual corrected vectors in W and
an old first functional that kills only the compensation pivot. -/
theorem actual_one_relation_induced_group_adjoint_pairing
    {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hG : k∉G)
    (cov : ι→A→ₗ[ℂ] ℂ)
    (D Dp : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • cov i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • cov i)
    (a : A) (aG : ∀ j∈G,cov j a=1) (ak : cov k a=0)
    (x y : {i // i∈G}→ℂ) :
    (∑ i : {i // i∈G},star (x i)*Dp (actualOneRelationGroupSection I G k hk y) i.1)=
      ∑ i : {i // i∈G},star (D (actualOneRelationGroupSection I G k hk x) i.1)*y i := by
  classical
  let X := actualOneRelationGroupSection I G k hk x
  let Y := actualOneRelationGroupSection I G k hk y
  have H := congrArg (fun l : A→ₗ[ℂ] ℂ => l a) (mixed X Y)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at H
  have HX (i : ι) (hi : i∉G) : (star ((X:ι→ℂ) i)*Dp Y i)*cov i a=0 := by
    by_cases h : i=k
    · subst i
      rw [ak,mul_zero]
    · rw [actual_one_relation_group_section_outside I G k hk x i hi h,star_zero,zero_mul,zero_mul]
  have HY (i : ι) (hi : i∉G) : (star (D X i)*(Y:ι→ℂ) i)*cov i a=0 := by
    by_cases h : i=k
    · subst i
      rw [ak,mul_zero]
    · rw [actual_one_relation_group_section_outside I G k hk y i hi h,mul_zero,zero_mul]
  have h1 :
      (∑ i : {i // i∈G},star (x i)*Dp Y i.1)=∑ i,(star ((X:ι→ℂ) i)*Dp Y i)*cov i a := by
    calc
      _ = ∑ i : {i // i∈G},(star ((X:ι→ℂ) i.1)*Dp Y i.1)*cov i.1 a := by
        apply Finset.sum_congr rfl
        intro i _
        rw [aG _ i.2,mul_one,actual_one_relation_group_section_inside I G k hk hG]
      _ = ∑ i∈Finset.univ.filter (fun i=>i∈G),(star ((X:ι→ℂ) i)*Dp Y i)*cov i a :=
        by
          rw [←Finset.subtype_univ (fun i => i∈G)]
          exact Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun i => i∈G)
            (fun i => (star ((X:ι→ℂ) i)*Dp Y i)*cov i a)
      _ = _ := Finset.sum_filter_of_ne (fun i _ hn => Classical.byContradiction (fun hi => hn (HX i hi)))
  have h2 :
      (∑ i : {i // i∈G},star (D X i.1)*y i)=∑ i,(star (D X i)*(Y:ι→ℂ) i)*cov i a := by
    calc
      _ = ∑ i : {i // i∈G},(star (D X i.1)*(Y:ι→ℂ) i.1)*cov i.1 a := by
        apply Finset.sum_congr rfl
        intro i _
        rw [aG _ i.2,mul_one,actual_one_relation_group_section_inside I G k hk hG]
      _ = ∑ i∈Finset.univ.filter (fun i=>i∈G),(star (D X i)*(Y:ι→ℂ) i)*cov i a :=
        by
          rw [←Finset.subtype_univ (fun i => i∈G)]
          exact Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun i => i∈G)
            (fun i => (star (D X i)*(Y:ι→ℂ) i)*cov i a)
      _ = _ := Finset.sum_filter_of_ne (fun i _ hn => Classical.byContradiction (fun hi => hn (HY i hi)))
  exact h1.trans (H.trans h2.symm)

#print axioms actual_one_relation_induced_group_adjoint_pairing
end PPTRank
