import Suite.RankV10ActualCoreExternalLedger
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- Coefficient extraction in the single-relation mixed identity.
This is over the true first-functional space, and does not require a
basis of that space to have been chosen. -/
theorem actual_single_relation_mixed_three_coefficients_vanish
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (li lj lk : V) (hli : li≠0) (hlj : lj≠0)
    (distinct : ¬∃ c : ℂ,li=c • lj)
    (outside : lk∉Submodule.span ℂ ({li,lj}:Set V))
    (a b c d : ℂ) (mixed : a • li+c • lk=b • lj+d • lk) :
    a=0 ∧ b=0 := by
  let P : Submodule ℂ V := Submodule.span ℂ ({li,lj}:Set V)
  have hi : li∈P := Submodule.subset_span (by simp)
  have hj : lj∈P := Submodule.subset_span (by simp)
  have hcd : c=d := by
    by_contra H
    have hcd' : c-d≠0 := sub_ne_zero.mpr H
    have hz : (c-d) • lk=b • lj-a • li := by
      rw [sub_smul]
      apply (sub_eq_sub_iff_add_eq_add).mpr
      simpa [add_comm,add_left_comm,add_assoc] using mixed
    have HH : (c-d) • lk∈P := hz.symm ▸ P.sub_mem (P.smul_mem _ hj) (P.smul_mem _ hi)
    exact outside ((P.smul_mem_iff hcd').mp HH)
  have h : a • li=b • lj := by rw [hcd] at mixed; exact add_right_cancel mixed
  have ha : a=0 := by
    by_contra H
    apply distinct
    refine ⟨a⁻¹*b,?_⟩
    have hh := congrArg (fun v : V => a⁻¹ • v) h
    simpa only [smul_smul,inv_mul_cancel₀ H,one_smul] using hh
  have hb : b=0 := by
    rw [ha,zero_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hlj
  exact ⟨ha,hb⟩

/-- If two covectors are not proportional to the fixed one, and the
second lies in the first pair's plane, their two planes coincide.
This provides the same third core pivot for both differences. -/
theorem actual_single_relation_pair_planes_equal
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (li lj lk : V)
    (hij : ¬∃ c : ℂ,lj=c • li) (hik : ¬∃ c : ℂ,lk=c • li)
    (hk : lk∈Submodule.span ℂ ({li,lj}:Set V)) :
    Submodule.span ℂ ({li,lj}:Set V)=Submodule.span ℂ ({li,lk}:Set V) := by
  have hk' := Submodule.mem_span_pair.mp hk
  obtain ⟨a,b,hab⟩ := hk'
  have hb : b≠0 := by
    intro H
    apply hik
    refine ⟨a,?_⟩
    rw [H,zero_smul,add_zero] at hab
    exact hab.symm
  have hsolve : lj=b⁻¹ • (lk-a • li) := by
    have he : lk-a • li=b • lj := by rw [←hab,add_sub_cancel_left]
    rw [he,smul_smul,inv_mul_cancel₀ hb,one_smul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact Submodule.subset_span (by simp)
    · rw [hsolve]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact Submodule.subset_span (by simp)
    · exact hk

#print axioms actual_single_relation_mixed_three_coefficients_vanish
#print axioms actual_single_relation_pair_planes_equal
end PPTRank
