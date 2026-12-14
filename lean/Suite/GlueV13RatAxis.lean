import Suite.GlueV13Rational
import Suite.GlueV11Coordinates

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] [DecidableEq J]

theorem rat_toMatrix_linear_equiv_both (e : (J → ℚ) ≃ₗ[ℚ] (J → ℚ)) :
    LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 ∧
    LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
  constructor
  · apply (LinearMap.toMatrix' : ((J → ℚ) →ₗ[ℚ] J → ℚ) ≃ₗ[ℚ] Matrix J J ℚ).symm.injective
    change (_ * _ : Matrix J J ℚ).mulVecLin = (1 : Matrix J J ℚ).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
    change (Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)).comp
      (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)) = LinearMap.id
    simp
  · apply (LinearMap.toMatrix' : ((J → ℚ) →ₗ[ℚ] J → ℚ) ≃ₗ[ℚ] Matrix J J ℚ).symm.injective
    change (_ * _ : Matrix J J ℚ).mulVecLin = (1 : Matrix J J ℚ).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
    change (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)).comp
      (Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)) = LinearMap.id
    simp

/-- Any chosen nonzero factor can be put on any specified coordinate
axis by an invertible local change. This is basis extension inside the
actual finite type, not a presupposed coordinate representation. -/
theorem rat_vector_to_coordinate_axis (a : J → ℚ) (ha : a ≠ 0) (j : J) :
    ∃ A Ai : Matrix J J ℚ, A*Ai=1 ∧ Ai*A=1 ∧ A*ᵥa=Pi.single j 1 := by
  classical
  let h : LinearIndepOn ℚ id ({a} : Set (J → ℚ)) := LinearIndepOn.id_singleton ℚ ha
  let I := h.extend (Set.subset_univ _)
  let b : Basis I ℚ (J → ℚ) := Basis.extend h
  letI : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let q : I := ⟨a,h.subset_extend _ (Set.mem_singleton _)⟩
  have he : Fintype.card J = Fintype.card I := by
    calc
      _ = Module.finrank ℚ (J → ℚ) := by rw [Module.finrank_pi]
      _ = _ := Module.finrank_eq_card_basis b
  let e₀ := Fintype.equivOfCardEq he
  let e : J ≃ I := (Equiv.swap j (e₀.symm q)).trans e₀
  have ej : e j = q := by simp [e]
  let B : Basis J ℚ (J → ℚ) := b.reindex e.symm
  have bj : B j = a := by
    rw [Basis.reindex_apply]
    change b (e j) = a
    rw [ej]
    exact Basis.extend_apply_self h q
  let F := B.equivFun
  refine ⟨LinearMap.toMatrix' F.toLinearMap,LinearMap.toMatrix' F.symm.toLinearMap,
    (rat_toMatrix_linear_equiv_both F).1,(rat_toMatrix_linear_equiv_both F).2,?_⟩
  change (Matrix.toLin' (LinearMap.toMatrix' F.toLinearMap)) a = _
  rw [Matrix.toLin'_toMatrix',LinearEquiv.coe_coe]
  change B.equivFun a = _
  rw [← bj]
  funext k
  rw [B.equivFun_self]
  simp [Pi.single_apply,eq_comm]

#print axioms rat_vector_to_coordinate_axis
end LeanSuite.GlueV10
