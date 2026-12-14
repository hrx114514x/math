import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
/-- Orthogonalizing each of two linearly different unit incidences
against the other does not manufacture orthogonality between them. -/
theorem orthogonalized_gram_incidence_pair_orthogonal_only_if_original
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) (hB : ⟪b,b⟫_ℂ=1)
    (hInd : a-⟪b,a⟫_ℂ • b≠0)
    (hOrth : ⟪a-⟪b,a⟫_ℂ • b,b-⟪a,b⟫_ℂ • a⟫_ℂ=0) :
    ⟪a,b⟫_ℂ=0 := by
  let c := a-⟪b,a⟫_ℂ • b
  have hbc : ⟪b,c⟫_ℂ=0 := by simp [c,inner_sub_right,inner_smul_right,hB]
  have hcb : ⟪c,b⟫_ℂ=0 := by rw [←inner_conj_symm,hbc,map_zero]
  have hcc : ⟪c,c⟫_ℂ≠0 := fun H => hInd (inner_self_eq_zero.mp H)
  have hca : ⟪c,a⟫_ℂ=⟪c,c⟫_ℂ := by simp [c,inner_sub_left,inner_sub_right,inner_smul_right,hcb]
  change ⟪c,b-⟪a,b⟫_ℂ • a⟫_ℂ=0 at hOrth
  rw [inner_sub_right,inner_smul_right,hcb,hca,zero_sub,neg_eq_zero] at hOrth
  exact (mul_eq_zero.mp hOrth).resolve_right hcc

/-- Given the actual nonzero rank-one projection of a test vector,
the corresponding orthogonalized connector coefficient is nonzero. -/
theorem orthogonalized_connector_pairing_nonzero_of_actual_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : Submodule ℂ E) (v a b : E) (ha : a∈L) (hb : b∈L)
    (hA : ⟪a,a⟫_ℂ=1) (hInd : b-⟪a,b⟫_ℂ • a≠0)
    (t : ℂ) (ht : t≠0) (hProj : (L.orthogonalProjection v:E)=t • b) :
    ⟪v,b-⟪a,b⟫_ℂ • a⟫_ℂ≠0 := by
  let c := b-⟪a,b⟫_ℂ • a
  have hc : c∈L := L.sub_mem hb (L.smul_mem _ ha)
  have hac : ⟪a,c⟫_ℂ=0 := by simp [c,inner_sub_right,inner_smul_right,hA]
  have hbc : ⟪b,c⟫_ℂ=⟪c,c⟫_ℂ := by
    nth_rw 2 [show c=b-⟪a,b⟫_ℂ • a from rfl]
    rw [inner_sub_left,inner_smul_left,hac,mul_zero,sub_zero]
  have H := L.orthogonalProjection_inner_eq_zero v c hc
  change ⟪v-(L.orthogonalProjection v:E),c⟫_ℂ=0 at H
  rw [inner_sub_left,sub_eq_zero,hProj,inner_smul_left,hbc] at H
  exact H.symm ▸ mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr ht)
    (fun hh => hInd (inner_self_eq_zero.mp hh))
#print axioms orthogonalized_gram_incidence_pair_orthogonal_only_if_original
#print axioms orthogonalized_connector_pairing_nonzero_of_actual_projection
end PPTRank
