import Suite.RankV10ExteriorCoordinatePairing
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2200000
/-- Contract the actual second exterior slot against a fixed vector. -/
noncomputable def coordinateWedgeSecondContract {I : Type*} [Fintype I]
    (v : I → ℂ) : (I × I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun M i := ∑ j, star (v j)*M (i,j)
  map_add' M N := by
    ext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a M := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem coordinate_wedge_contract_formula {I : Type*} [Fintype I]
    (v x y : I → ℂ) :
    coordinateWedgeSecondContract v (coordinateWedge x y)=
      coordinateHermitianPairing v y • x-coordinateHermitianPairing v x • y := by
  ext i
  simp only [coordinateWedgeSecondContract,LinearMap.coe_mk,AddHom.coe_mk,coordinateWedge,
    coordinateHermitianPairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact contraction step in the source no-skew proof. Weighted wedge
resolution and off-diagonal crossed orthogonality force the two
orthogonalized connector incidences to be orthogonal on the diagonal. -/
theorem contracted_wedge_resolution_forces_diagonal_cross_orthogonality
    {I K : Type*} [Fintype I] [Fintype K]
    (u v : I → ℂ) (a b : K → I → ℂ) (z : K → ℂ) (k : K)
    (hw : coordinateWedge u v=∑ l,z l • coordinateWedge (a l) (b l))
    (hvu : coordinateHermitianPairing v u=0)
    (hva : ∀ l, coordinateHermitianPairing v (a l)=0)
    (hbu : coordinateHermitianPairing (b k) u=0)
    (hCross : ∀ l, l≠k → coordinateHermitianPairing (b k) (a l)=0)
    (hz : z k≠0) (hbv : coordinateHermitianPairing v (b k)≠0) :
    coordinateHermitianPairing (b k) (a k)=0 := by
  classical
  have H := congrArg (coordinateWedgeSecondContract v) hw
  simp only [map_sum,map_smul,coordinate_wedge_contract_formula,hvu,hva,zero_smul,sub_zero] at H
  let T : (I → ℂ) →ₗ[ℂ] ℂ := {
    toFun := coordinateHermitianPairing (b k)
    map_add' := by intro x y; simp [coordinateHermitianPairing,mul_add,Finset.sum_add_distrib]
    map_smul' r x := by
      simp only [coordinateHermitianPairing,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  }
  have G := congrArg T H
  simp only [map_sum,map_smul,smul_eq_mul] at G
  change coordinateHermitianPairing v v * coordinateHermitianPairing (b k) u =
    ∑ l,z l*(coordinateHermitianPairing v (b l)*coordinateHermitianPairing (b k) (a l)) at G
  rw [hbu,mul_zero,Finset.sum_eq_single k] at G
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp G.symm).resolve_left hz)).resolve_left hbv
  · intro l _ hl
    simp [hCross l hl]
  · simp
#print axioms coordinate_wedge_contract_formula
#print axioms contracted_wedge_resolution_forces_diagonal_cross_orthogonality
end PPTRank
