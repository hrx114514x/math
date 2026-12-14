import Suite.RankV10ActualOneRelationNormalizeChart
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1500000

theorem actual_single_relation_missing_core_index_forces_rank_one_slice
    {A B E ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (v : OrthonormalBasis ι ℂ E)
    (α : ι→A→ₗ[ℂ] ℂ) (β : B→ₗ[ℂ](ι→ℂ))
    (old : ∀ k a b,⟪v k,C a b⟫_ℂ=α k a*β b k)
    (I : Finset ι) (rangeEq : LinearMap.range β=actualPureOneRelationSpace I)
    (i : ι) (hi : i∉I) :
    ∃ b : B,b≠0 ∧ Module.finrank ℂ (LinearMap.range (C.flip b))≤1 := by
  classical
  have H : oneRelationUnitVector i ∈actualPureOneRelationSpace I := by
    change (∑ j∈I,LinearMap.proj j) (oneRelationUnitVector i)=0
    simp [LinearMap.sum_apply,oneRelationUnitVector,Pi.single_apply,eq_comm,hi]
  rw [←rangeEq] at H
  obtain ⟨b,hb⟩ := H
  have hc (j : ι) : β b j=oneRelationUnitVector i j := congrFun hb j
  have hbne : b≠0 := by
    intro H
    have h := hc i
    simpa [H,oneRelationUnitVector,Pi.single_apply] using h
  have rep (a : A) : C a b=α i a • v i := by
    apply v.repr.injective
    funext j
    rw [v.repr_apply_apply,old,hc,map_smul]
    have H : v.repr (v i) j=oneRelationUnitVector i j := by
      rw [v.repr_apply_apply]
      simpa [oneRelationUnitVector,Pi.single_apply,eq_comm] using
        (orthonormal_iff_ite.mp v.orthonormal j i)
    change α j a*oneRelationUnitVector i j=α i a*v.repr (v i) j
    rw [H]
    by_cases z : j=i
    · subst j; rfl
    · simp [oneRelationUnitVector,Pi.single_apply,z,Ne.symm z]
  have H : LinearMap.range (C.flip b)≤Submodule.span ℂ ({v i}:Set E) := by
    rintro x ⟨a,rfl⟩
    change C a b∈_
    rw [rep]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact ⟨b,hbne,(Submodule.finrank_mono H).trans (finrank_span_le_card _)⟩

#print axioms actual_single_relation_missing_core_index_forces_rank_one_slice
end PPTRank
