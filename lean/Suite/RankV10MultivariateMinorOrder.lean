import Suite.RankV10MaximalMinorsLocalOrder
import Suite.RankV10HomogeneousShift
import Mathlib.Data.Complex.Basic

open scoped Matrix Polynomial BigOperators
namespace PPTRank
set_option maxHeartbeats 1800000

/-- Vanishing kernel columns at the affine origin force every actual
maximal minor to have total order at least the kernel dimension,
expressed in the scaling-variable ring. All polynomial entries are
allowed, not necessarily linear. -/
theorem polynomial_maximal_minors_lower_total_order
    {σ I K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix I K (MvPolynomial σ ℂ))
    (S : Finset K) (hS : ∀ i j, j ∈ S → MvPolynomial.constantCoeff (A i j) = 0)
    (rows : K → I) :
    Polynomial.X^S.card ∣
      scaleAllPolyVars σ ℂ (A.submatrix rows id).det := by
  let B := (scaleAllPolyVars σ ℂ).mapMatrix (A.submatrix rows id)
  rw [RingHom.map_det]
  change Polynomial.X^S.card ∣ B.det
  apply determinant_divisible_by_power_from_columns B Polynomial.X S
  intro i j hj
  apply Polynomial.X_dvd_iff.mpr
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (R := MvPolynomial σ ℂ) 0).comp
      (scaleAllPolyVars σ ℂ) (A (rows i) j) = 0
  rw [scaleAllPolyVars_at_zero,RingHom.comp_apply,hS _ _ hj,map_zero]

#print axioms polynomial_maximal_minors_lower_total_order
end PPTRank
