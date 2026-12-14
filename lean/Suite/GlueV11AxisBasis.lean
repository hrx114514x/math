import Suite.GlueV11Coordinates

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J]

theorem toMatrix_linear_equiv_both (e : (J → ℂ) ≃ₗ[ℂ] (J → ℂ)) :
    LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 ∧
    LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
  constructor
  · apply (LinearMap.toMatrix' : ((J → ℂ) →ₗ[ℂ] J → ℂ) ≃ₗ[ℂ] Matrix J J ℂ).symm.injective
    change (_ * _ : Matrix J J ℂ).mulVecLin = (1 : Matrix J J ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
    change (Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)).comp
      (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)) = LinearMap.id
    simp
  · apply (LinearMap.toMatrix' : ((J → ℂ) →ₗ[ℂ] J → ℂ) ≃ₗ[ℂ] Matrix J J ℂ).symm.injective
    change (_ * _ : Matrix J J ℂ).mulVecLin = (1 : Matrix J J ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
    change (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)).comp
      (Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)) = LinearMap.id
    simp

/-- Any chosen nonzero factor can be put on any specified coordinate
axis by an invertible local change. This is basis extension inside the
actual finite type, not a presupposed coordinate representation. -/
theorem vector_to_coordinate_axis (a : J → ℂ) (ha : a ≠ 0) (j : J) :
    ∃ A Ai : Matrix J J ℂ, A*Ai=1 ∧ Ai*A=1 ∧ A*ᵥa=Pi.single j 1 := by
  classical
  let h : LinearIndepOn ℂ id ({a} : Set (J → ℂ)) := LinearIndepOn.id_singleton ℂ ha
  let I := h.extend (Set.subset_univ _)
  let b : Basis I ℂ (J → ℂ) := Basis.extend h
  letI : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let q : I := ⟨a,h.subset_extend _ (Set.mem_singleton _)⟩
  have he : Fintype.card J = Fintype.card I := by
    calc
      _ = Module.finrank ℂ (J → ℂ) := by rw [Module.finrank_pi]
      _ = _ := Module.finrank_eq_card_basis b
  let e₀ := Fintype.equivOfCardEq he
  let e : J ≃ I := (Equiv.swap j (e₀.symm q)).trans e₀
  have ej : e j = q := by simp [e]
  let B : Basis J ℂ (J → ℂ) := b.reindex e.symm
  have bj : B j = a := by
    rw [Basis.reindex_apply]
    change b (e j) = a
    rw [ej]
    exact Basis.extend_apply_self h q
  let F := B.equivFun
  refine ⟨LinearMap.toMatrix' F.toLinearMap,LinearMap.toMatrix' F.symm.toLinearMap,
    (toMatrix_linear_equiv_both F).1,(toMatrix_linear_equiv_both F).2,?_⟩
  change (Matrix.toLin' (LinearMap.toMatrix' F.toLinearMap)) a = _
  rw [Matrix.toLin'_toMatrix',LinearEquiv.coe_coe]
  change B.equivFun a = _
  rw [← bj]
  funext k
  rw [B.equivFun_self]
  simp [Pi.single_apply,eq_comm]

#print axioms vector_to_coordinate_axis
end LeanSuite.GlueV10
