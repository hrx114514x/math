import Suite.RankV10ExteriorCoordinatePairing
import Suite.RankV10OrthogonalizedGramConnectorIncidence
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000
/-- The two actual orthogonalized incidences have a nonzero wedge
scale factor when the original incidence vectors are unit and not parallel. -/
theorem orthogonalized_incidence_wedge_scale_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) (hA : ⟪a,a⟫_ℂ=1) (hB : ⟪b,b⟫_ℂ=1)
    (hInd : a-⟪b,a⟫_ℂ • b≠0) : 1-⟪b,a⟫_ℂ*⟪a,b⟫_ℂ≠0 := by
  let c := a-⟪b,a⟫_ℂ • b
  have hbc : ⟪b,c⟫_ℂ=0 := by simp [c,inner_sub_right,inner_smul_right,hB]
  have hcb : ⟪c,b⟫_ℂ=0 := by rw [←inner_conj_symm,hbc,map_zero]
  have H : ⟪c,c⟫_ℂ=1-⟪b,a⟫_ℂ*⟪a,b⟫_ℂ := by
    have G : ⟪c,c⟫_ℂ=⟪c,a⟫_ℂ := by
      nth_rw 2 [show c=a-⟪b,a⟫_ℂ • b from rfl]
      rw [inner_sub_right,inner_smul_right,hcb,mul_zero,sub_zero]
    rw [G]
    change ⟪a-⟪b,a⟫_ℂ • b,a⟫_ℂ=_
    have hb : star ⟪b,a⟫_ℂ=⟪a,b⟫_ℂ := inner_conj_symm _ _
    rw [inner_sub_left,inner_smul_left,hA,starRingEnd_apply,hb]
    ring
  exact H ▸ (fun hz => hInd (inner_self_eq_zero.mp hz))

theorem coordinate_orthogonalized_wedge_scale
    {I : Type*} (a b : I → ℂ) (s t : ℂ) :
    coordinateWedge (a-s • b) (b-t • a)=(1-s*t) • coordinateWedge a b := by
  funext ij
  simp only [coordinateWedge,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
#print axioms orthogonalized_incidence_wedge_scale_ne_zero
#print axioms coordinate_orthogonalized_wedge_scale
end PPTRank
