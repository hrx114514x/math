import Suite.RankV10ActualSingleRelationPivotReconstruct
namespace PPTRank
set_option maxHeartbeats 2400000

theorem actual_single_relation_nonproportional_symm
    {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : V) (hy : y≠0)
    (h : ¬∃ c : ℂ,x=c • y) : ¬∃ c : ℂ,y=c • x := by
  rintro ⟨c,hc⟩
  have hc0 : c≠0 := fun H => hy (by simpa [H] using hc)
  apply h
  refine ⟨c⁻¹,?_⟩
  rw [hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]

/-- From the actual mixed Gram identity, every projected row
annihilates the common kernel in W of its own proportional group's
coordinates. This derives, rather than assumes, the virtual block. -/
theorem actual_one_relation_mixed_rows_kill_outside_group
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V]
    (I : Finset ι) (cov : ι→V) (hnz : ∀ i,cov i≠0)
    (third : ∀ i j,∃ k∈I,cov k∉Submodule.span ℂ ({cov i,cov j}:Set V))
    (D Dp : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • cov i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • cov i)
    (i : ι) (G : Finset ι)
    (group : ∀ j,j∈G↔∃ c : ℂ,cov i=c • cov j)
    (x : actualPureOneRelationSpace I) (hx : ∀ j∈G,(x:ι→ℂ) j=0) :
    D x i=0 ∧ Dp x i=0 := by
  classical
  obtain ⟨k,hk,hki⟩ := third i i
  have hkG : k∉G := by
    intro H
    obtain ⟨a,ha⟩ := (group k).mp H
    have hA : a≠0 := fun H => hnz i (by simpa [H] using ha)
    have HH : cov k=a⁻¹ • cov i := by rw [ha,smul_smul,inv_mul_cancel₀ hA,one_smul]
    apply hki
    rw [HH]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have indep (j l : ι) (hl : l∈I) (hj : j∉G)
      (ho : cov l∉Submodule.span ℂ ({cov i,cov j}:Set V)) :
      D (actualPureOneRelationPivotVector I l j hl) i=0 ∧
      Dp (actualPureOneRelationPivotVector I l j hl) i=0 := by
    have H : ¬∃ c : ℂ,cov i=c • cov j := fun HH => hj ((group j).mpr HH)
    have hJ := actual_one_relation_independent_pivot_mixed_vanish I cov D Dp mixed
      i j l hl (hnz i) (hnz j) H ho
    have ho' : cov l∉Submodule.span ℂ ({cov j,cov i}:Set V) := by
      simpa only [Set.pair_comm] using ho
    have hI := actual_one_relation_independent_pivot_mixed_vanish I cov D Dp mixed
      j i l hl (hnz j) (hnz i) (actual_single_relation_nonproportional_symm _ _ (hnz j) H) ho'
    exact ⟨hI.2,hJ.1⟩
  have pivot (j : ι) (hj : j∉G) :
      D (actualPureOneRelationPivotVector I k j hk) i=0 ∧
      Dp (actualPureOneRelationPivotVector I k j hk) i=0 := by
    by_cases hjI : j∈I
    · by_cases ht : cov k∈Submodule.span ℂ ({cov i,cov j}:Set V)
      · obtain ⟨l,hl,hol⟩ := third i j
        have hji : ¬∃ c : ℂ,cov j=c • cov i :=
          actual_single_relation_nonproportional_symm _ _ (hnz j) (fun H => hj ((group j).mpr H))
        have hki' : ¬∃ c : ℂ,cov k=c • cov i :=
          actual_single_relation_nonproportional_symm _ _ (hnz k) (fun H => hkG ((group k).mpr H))
        have he := actual_single_relation_pair_planes_equal (cov i) (cov j) (cov k) hji hki' ht
        have hol' : cov l∉Submodule.span ℂ ({cov i,cov k}:Set V) := he ▸ hol
        obtain ⟨hDj,hDpj⟩ := indep j l hl hj hol
        obtain ⟨hDk,hDpk⟩ := indep k l hl hkG hol'
        have H : actualPureOneRelationPivotVector I k j hk=
            actualPureOneRelationPivotVector I l j hl-actualPureOneRelationPivotVector I l k hl := by
          apply Subtype.ext
          change oneRelationUnitVector j-(if j∈I then 1 else 0:ℂ) • oneRelationUnitVector k=
            (oneRelationUnitVector j-(if j∈I then 1 else 0:ℂ) • oneRelationUnitVector l)-
            (oneRelationUnitVector k-(if k∈I then 1 else 0:ℂ) • oneRelationUnitVector l)
          simp only [if_pos hjI,if_pos hk,one_smul]
          abel
        rw [H,map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,hDj,hDk,hDpj,hDpk,sub_self]
        exact ⟨rfl,rfl⟩
      · exact indep j k hk hj ht
    · obtain ⟨l,hl,hol⟩ := third i j
      have H : actualPureOneRelationPivotVector I k j hk=actualPureOneRelationPivotVector I l j hl := by
        apply Subtype.ext
        change oneRelationUnitVector j-(if j∈I then 1 else 0:ℂ) • oneRelationUnitVector k=
          oneRelationUnitVector j-(if j∈I then 1 else 0:ℂ) • oneRelationUnitVector l
        simp [hjI]
      rw [H]
      exact indep j l hl hj hol
  let r := (LinearMap.proj i).comp D
  let rp := (LinearMap.proj i).comp Dp
  exact ⟨actual_one_relation_group_zero_on_projected_kernel I G k hk r (fun j hj => (pivot j hj).1) x hx,
    actual_one_relation_group_zero_on_projected_kernel I G k hk rp (fun j hj => (pivot j hj).2) x hx⟩

#print axioms actual_one_relation_mixed_rows_kill_outside_group
end PPTRank
