import Suite.RankV10ActualSingleRelationGroupAdjoint
namespace PPTRank
set_option maxHeartbeats 1300000

/-- The maps recovered by compensated sections really agree with
the projected original rows on the whole hyperplane, and therefore
are an actual block-diagonal completion, not a different model. -/
theorem actual_one_relation_group_completion_agrees_on_hyperplane
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hkG : k∉G)
    (cov : ι→V) (hnz : ∀ i,cov i≠0)
    (third : ∀ i j,∃ l∈I,cov l∉Submodule.span ℂ ({cov i,cov j}:Set V))
    (group : ∀ i∈G,∀ j,j∈G↔∃ c:ℂ,cov i=c • cov j)
    (D Dp : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • cov i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • cov i)
    (x : actualPureOneRelationSpace I) (i : ι) (hi : i∈G) :
    let y := actualOneRelationGroupSection I G k hk (fun j => (x:ι→ℂ) j.1)
    D y i=D x i ∧ Dp y i=Dp x i := by
  intro y
  have hy (j : ι) (hj : j∈G) : ((x-y:actualPureOneRelationSpace I):ι→ℂ) j=0 := by
    change (x:ι→ℂ) j-(y:ι→ℂ) j=0
    have H : (y:ι→ℂ) j=(x:ι→ℂ) j :=
      actual_one_relation_group_section_inside I G k hk hkG _ ⟨j,hj⟩
    rw [H,sub_self]
  obtain ⟨hD,hDp⟩ := actual_one_relation_mixed_rows_kill_outside_group
    I cov hnz third D Dp mixed i G (group i hi) (x-y) hy
  rw [map_sub,Pi.sub_apply] at hD hDp
  exact ⟨(sub_eq_zero.mp hD).symm,(sub_eq_zero.mp hDp).symm⟩

#print axioms actual_one_relation_group_completion_agrees_on_hyperplane
end PPTRank
