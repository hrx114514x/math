import Suite.RankV10ActualSingleRelationThirdCovector
namespace PPTRank
set_option maxHeartbeats 1200000

theorem actual_one_relation_group_has_old_normalizing_direction
    {ι U : Type*} [DecidableEq ι]
    [AddCommGroup U] [Module ℂ U]
    (I G : Finset ι) (cov : ι→U→ₗ[ℂ] ℂ)
    (i : ι) (hi : i∈G) (hi0 : cov i≠0)
    (same : ∀ j∈G,cov j=cov i)
    (third : ∀ j j',∃ k∈I,cov k∉Submodule.span ℂ ({cov j,cov j'}:Set (U→ₗ[ℂ] ℂ))) :
    ∃ k∈I,k∉G ∧ ∃ u : U,(∀ j∈G,cov j u=1) ∧ cov k u=0 := by
  classical
  obtain ⟨k,hk,hn⟩ := third i i
  have hkn : k∉G := by
    intro H
    apply hn
    rw [same k H]
    exact Submodule.subset_span (by simp)
  have hk0 : cov k≠0 := fun Z => hn (Z.symm ▸ Submodule.zero_mem _)
  have nonzero : ∃ u : U,cov k u=0 ∧ cov i u≠0 := by
    by_contra! h
    obtain ⟨x,hx⟩ : ∃ x : U,cov k x≠0 := by
      apply not_forall.mp
      intro hu
      exact hk0 (LinearMap.ext hu)
    let y := (cov k x)⁻¹ • x
    have hy : cov k y=1 := by simp [y,hx]
    have H : cov i=(cov i y) • cov k := by
      ext z
      have N : cov k (z-(cov k z) • y)=0 := by simp [hy]
      have Z := h _ N
      simpa [map_sub,smul_eq_mul,mul_comm,sub_eq_zero] using Z
    by_cases Z : cov i y=0
    · exact hi0 (by simpa [Z] using H)
    · apply hn
      have hh : cov k = (cov i y)⁻¹ • cov i := by
        nth_rw 2 [H]
        rw [smul_smul,inv_mul_cancel₀ Z,one_smul]
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨u,hu,hu0⟩ := nonzero
  refine ⟨k,hk,hkn,(cov i u)⁻¹ • u,?_,?_⟩
  · intro j hj
    simp [same j hj,hu0]
  · simp [hu]

#print axioms actual_one_relation_group_has_old_normalizing_direction
end PPTRank
