import Suite.FKSSamplingDeterminantBits
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace FKS
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
variable {P : Type} [DecidableEq P] [Fintype P]

def samplingBorderMinor (A : Matrix P P ℤ) (b c : P→ℤ) (d : ℤ) :
    Matrix (P⊕Unit) (P⊕Unit) ℤ :=
  Matrix.fromBlocks A (fun i _=>b i) (fun _ j=>c j) (fun _ _=>d)

/-- Exact rational entry remaining after cancelling a square pivot
subsystem, written as a ratio of two integral minors. -/
theorem sampling_gaussian_border_minor (A : Matrix P P ℤ) (b c : P→ℤ) (d : ℤ)
    (l : P→ℚ) (hA : A.det≠0)
    (hCancel : ∀ j,∑ i,l i*(A i j:ℚ)=(c j:ℚ)) :
    (d:ℚ)-(∑ i,l i*(b i:ℚ)) =
      ((samplingBorderMinor A b c d).det:ℚ)/(A.det:ℚ) := by
  classical
  let Q := A.map (Int.castRingHom ℚ)
  let B : Matrix P Unit ℚ := fun i _=>b i
  let C : Matrix Unit P ℚ := fun _ j=>c j
  let D : Matrix Unit Unit ℚ := fun _ _=>d
  let L : Matrix Unit P ℚ := fun _ i=>l i
  have hCast : (A.det:ℚ)=Q.det := Int.cast_det A
  have hQ : Q.det≠0 := by rw [← hCast]; exact_mod_cast hA
  letI : Invertible Q := Matrix.invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hQ)
  have hL : L*Q=C := by
    ext i j
    exact hCancel j
  have hEq : C*⅟ Q=L := by rw [← hL,Matrix.mul_assoc,mul_invOf_self,Matrix.mul_one]
  have hFull : (samplingBorderMinor A b c d).map (Int.castRingHom ℚ)=
      Matrix.fromBlocks Q B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hDet : ((samplingBorderMinor A b c d).det:ℚ)=
      Q.det*((d:ℚ)-∑ i,l i*(b i:ℚ)) := by
    rw [Int.cast_det]
    change ((samplingBorderMinor A b c d).map (Int.castRingHom ℚ)).det=_
    rw [hFull,Matrix.det_fromBlocks₁₁,hEq,Matrix.det_unique (D-L*B)]
    rfl
  apply (eq_div_iff (by exact_mod_cast hA)).mpr
  rw [hDet,hCast]
  ring

theorem sampling_gaussian_border_minor_size (A : Matrix P P ℤ) (b c : P→ℤ) (d : ℤ)
    (hA : ∀ i j,|A i j|≤1) (hb : ∀ i,|b i|≤1) (hc : ∀ i,|c i|≤1) (hd : |d|≤1) :
    |A.det|≤((Fintype.card P).factorial:ℤ) ∧
      |(samplingBorderMinor A b c d).det|≤((Fintype.card P+1).factorial:ℤ) := by
  have H (i j : P⊕Unit) : |samplingBorderMinor A b c d i j|≤(1:ℕ) := by
    cases i <;> cases j
    · apply hA
    · apply hb
    · apply hc
    · exact hd
  constructor
  · simpa using sampling_int_determinant_bound A 1 hA
  · simpa [Fintype.card_sum] using sampling_int_determinant_bound (samplingBorderMinor A b c d) 1 H

#print axioms sampling_gaussian_border_minor
#print axioms sampling_gaussian_border_minor_size
end FKS
