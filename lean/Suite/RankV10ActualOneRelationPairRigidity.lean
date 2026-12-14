import Suite.RankV10ActualOneRelationImageChart
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1300000

theorem actual_single_relation_pair_proportional_forces_rank_one_slice
    {A B E ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (v : OrthonormalBasis ι ℂ E)
    (α : ι→A→ₗ[ℂ] ℂ) (β : B→ₗ[ℂ](ι→ℂ))
    (old : ∀ k a b,⟪v k,C a b⟫_ℂ=α k a*β b k)
    (I : Finset ι) (rangeEq : LinearMap.range β=actualPureOneRelationSpace I)
    (i j : ι) (hi : i∈I) (hj : j∈I) (hij : i≠j)
    (c : ℂ) (prop : α i=c • α j) :
    ∃ b : B,b≠0 ∧ Module.finrank ℂ (LinearMap.range (C.flip b))≤1 := by
  classical
  let w := actualPureOneRelationPivotVector I j i hj
  have hw : (w:ι→ℂ)∈LinearMap.range β := rangeEq.symm ▸ w.property
  obtain ⟨b,hb⟩ := hw
  have hc (k : ι) : β b k=oneRelationUnitVector i k-oneRelationUnitVector j k := by
    have H := congrFun hb k
    simpa [w,actualPureOneRelationPivotVector,hi] using H
  have hbne : b≠0 := by
    intro H
    have Q := hc i
    simpa [H,oneRelationUnitVector,Pi.single_apply,hij,hij.symm] using Q
  let z := c • v i-v j
  have rep (a : A) : C a b=α j a • z := by
    apply v.repr.injective
    funext k
    rw [v.repr_apply_apply, old, hc]
    rw [map_smul,map_sub]
    have hv (u : ι) : v.repr (v u) k=oneRelationUnitVector u k := by
      rw [v.repr_apply_apply]
      simpa [oneRelationUnitVector,Pi.single_apply,eq_comm] using
        (orthonormal_iff_ite.mp v.orthonormal k u)
    simp only [PiLp.smul_apply,PiLp.sub_apply,hv,z, map_smul,map_sub,smul_eq_mul]
    by_cases hki : k=i
    · subst k
      simp [oneRelationUnitVector,Pi.single_apply,hij,hij.symm,prop,mul_comm]
    · by_cases hkj : k=j
      · subst k
        simp [oneRelationUnitVector,Pi.single_apply,hij,hij.symm]
      · simp [oneRelationUnitVector,Pi.single_apply,hki,Ne.symm hki,hkj,Ne.symm hkj]
  have H : LinearMap.range (C.flip b)≤Submodule.span ℂ ({z}:Set E) := by
    rintro x ⟨a,rfl⟩
    change C a b∈_
    rw [rep]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨b,hbne,(Submodule.finrank_mono H).trans ?_⟩
  exact finrank_span_le_card _

#print axioms actual_single_relation_pair_proportional_forces_rank_one_slice
end PPTRank
