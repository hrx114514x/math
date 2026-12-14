import Suite.MatroidPressureRankCert

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem minor_right_inverse : minorMatrix F * inverse = 1 := by
  ext i j
  calc
    (minorMatrix F * inverse) i j = ∑ e ∈ rowSetMinor i, inverse e j := by
      simp [Matrix.mul_apply, minorMatrix, ite_mul, ← Finset.sum_filter]
    _ = if i = j then 1 else 0 := minor_inverse_entries i j
    _ = (1 : Matrix Elem Elem F) i j := Matrix.one_apply.symm

theorem minor_det_modular_ne_zero : (minorMatrix F).det ≠ 0 := by
  intro hz
  have h := congrArg (fun A : Matrix Elem Elem F => A.det) minor_right_inverse
  change (minorMatrix F * inverse).det = (1 : Matrix Elem Elem F).det at h
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

theorem map_minor (R S : Type) [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (minorMatrix R) = minorMatrix S := by
  ext i j
  by_cases h : j ∈ rowSetMinor i <;> simp [minorMatrix, h]

-- Type-generic transfer avoids reducing a determinant at a concrete size.
theorem transfer_matrix {n R K : Type} [Fintype n] [DecidableEq n]
    [Field R] [CharZero R] [CommRing K] (M : Matrix n n ℤ)
    (A : Matrix n n R) (B : Matrix n n K)
    (hA : (Int.castRingHom R).mapMatrix M = A)
    (hB : (Int.castRingHom K).mapMatrix M = B)
    (hmB : B.det ≠ 0) : Function.Injective A.mulVec := by
  have hm : M.det ≠ 0 := by
    intro hz
    apply hmB
    rw [← hB, ← RingHom.map_det, hz, map_zero]
  have hmA : A.det ≠ 0 := by
    intro hz
    apply hm
    rw [← hA, ← RingHom.map_det] at hz
    exact Int.cast_eq_zero.mp hz
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hmA.isUnit)

theorem minor_injective (R : Type) [Field R] [CharZero R] :
    Function.Injective (minorMatrix R).mulVec :=
  transfer_matrix (minorMatrix ℤ) (minorMatrix R) (minorMatrix F)
    (map_minor ℤ R (Int.castRingHom R)) (map_minor ℤ F (Int.castRingHom F))
    minor_det_modular_ne_zero

#print axioms minor_injective

end MatroidPressure
