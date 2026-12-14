import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

open scoped Matrix
namespace PPTRank
open Matrix

/-- Algebraic core of the simultaneous representative shift. If the
same reduced rational coordinate is represented by every maximal-minor
Cramer quotient, its denominator divides every minor. Absence of a
common irreducible divisor then makes this denominator a unit. This
does not infer the absence of a divisor from mere generic full rank. -/
theorem reduced_denominator_unit_of_minor_cross_products
    {R I : Type*} [CancelCommMonoidWithZero R] [UniqueFactorizationMonoid R]
    (num den : R) (minor crt : I → R) (hden : den ≠ 0)
    (red : IsRelPrime den num)
    (cross : ∀ j, den * crt j = num * minor j)
    (nodiv : ∀ p, Irreducible p → ∃ j, ¬p ∣ minor j) :
    IsUnit den := by
  have allDiv (j : I) : den ∣ minor j :=
    red.dvd_of_dvd_mul_left ⟨crt j, (cross j).symm⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor h hden
  obtain ⟨j,hj⟩ := nodiv p hp
  exact hj (hpd.trans (allDiv j))

/-- Cramer's numerator for a genuine solution of a square sub-block
is exactly the determinant times its coordinate, even over a ring. -/
theorem cramer_num_eq_minor_times_coordinate
    {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (x b : n → R) (sol : A *ᵥ x = b) (j : n) :
    (A.adjugate *ᵥ b) j = A.det * x j := by
  rw [← sol, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  rfl

#print axioms reduced_denominator_unit_of_minor_cross_products
#print axioms cramer_num_eq_minor_times_coordinate
end PPTRank
