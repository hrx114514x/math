import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- Coordinate realization of an exterior product as an antisymmetric
two-tensor (the unnormalized factor convention). -/
def coordinateWedge {I : Type*} (u v : I → ℂ) : I × I → ℂ :=
  fun ij => u ij.1*v ij.2-v ij.1*u ij.2

/-- Hermitian coordinate pairing for the finite model. -/
noncomputable def coordinateHermitianPairing {I : Type*} [Fintype I] (u v : I → ℂ) : ℂ :=
  ∑ i, star (u i)*v i

private theorem tensor_coordinate_pairing_factorizes
    {I : Type*} [Fintype I] (a b c d : I → ℂ) :
    (∑ ij : I × I, (star (a ij.1)*star (b ij.2))*(c ij.1*d ij.2)) =
      coordinateHermitianPairing a c * coordinateHermitianPairing b d := by
  calc
    _ = ∑ ij : I × I, (star (a ij.1)*c ij.1)*(star (b ij.2)*d ij.2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold coordinateHermitianPairing
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

private theorem tensor_coordinate_pairing_factorizes_reverse
    {I : Type*} [Fintype I] (a b c d : I → ℂ) :
    (∑ ij : I × I, (star (b ij.2)*star (a ij.1))*(c ij.1*d ij.2)) =
      coordinateHermitianPairing a c * coordinateHermitianPairing b d := by
  rw [← tensor_coordinate_pairing_factorizes]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- The exterior-square pairing is twice the determinant of the
cross pairing matrix. In particular it vanishes for rank-one cross
projections, with no invocation of exterior intersection theory. -/
theorem coordinate_wedge_pairing_is_twice_cross_determinant
    {I : Type*} [Fintype I] (u v x y : I → ℂ) :
    coordinateHermitianPairing (coordinateWedge u v) (coordinateWedge x y) =
      2 * (coordinateHermitianPairing u x * coordinateHermitianPairing v y -
        coordinateHermitianPairing u y * coordinateHermitianPairing v x) := by
  unfold coordinateHermitianPairing coordinateWedge
  simp only [Pi.sub_apply,star_sub,star_mul,sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [tensor_coordinate_pairing_factorizes_reverse,coordinateHermitianPairing]
  ring

#print axioms coordinate_wedge_pairing_is_twice_cross_determinant
end PPTRank
