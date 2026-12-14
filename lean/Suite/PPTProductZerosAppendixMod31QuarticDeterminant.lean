import Suite.PPTProductZerosAppendixMod31Eigenvector
import Mathlib.LinearAlgebra.Matrix.Block

open Polynomial
open scoped Matrix BigOperators
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4000

private abbrev QuartCoeff := ZMod 31

/-- Exact manuscript ordering: i=0..4, and j=0..4-i. -/
def pencilAppendixQuarticExponent (k : Fin 15) : ℕ × ℕ :=
  (#[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)][k.val]?).getD (0,0)

/-- Fifteen degree–14 representative coefficient lists in F_31[t]. -/
def pencilAppendixQuarticRep (k : Fin 15) : List QuartCoeff :=
  (#[
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,28,4,7,5,21,20,0,9,21,16,11,0,8,20],
    [11,4,28,8,2,22,9,13,24,27,13,23,11,28,8],
    [23,25,4,11,6,15,11,0,4,25,30,22,23,16,28],
    [3,10,25,22,4,5,23,26,15,23,20,15,22,25,16],
    [0,19,23,11,8,27,19,5,29,13,1,13,27,1,12],
    [19,21,19,13,8,12,26,21,7,15,2,30,13,19,1],
    [30,13,21,13,5,29,30,21,16,11,27,7,30,2,19],
    [14,13,29,3,23,4,23,25,23,4,30,11,2,7,5],
    [26,15,13,30,25,4,1,29,0,12,2,24,11,9,7],
    [19,7,12,21,13,15,10,2,9,11,2,25,29,1,4]
  ][k.val]?).getD []

def pencilAppendixQuarticCoefficientMatrix : Matrix (Fin 15) (Fin 15) QuartCoeff :=
  Matrix.of fun i j => ((pencilAppendixQuarticRep i)[j.val]?).getD 0

private def pencilAppendixQuarticElimination : Matrix (Fin 15) (Fin 15) QuartCoeff :=
  let A : Array (Array QuartCoeff) := #[
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    #[0,3,27,24,26,1,0,0,0,0,0,0,0,0,0],
    #[20,15,19,20,18,27,1,0,0,0,0,0,0,0,0],
    #[13,22,18,30,22,16,8,1,0,0,0,0,0,0,0],
    #[3,18,17,24,0,21,29,29,1,0,0,0,0,0,0],
    #[22,29,4,0,19,15,26,3,19,1,0,0,0,0,0],
    #[22,24,0,7,4,13,7,26,30,20,1,0,0,0,0],
    #[2,16,10,24,22,7,23,16,10,3,13,1,0,0,0],
    #[3,14,24,30,22,19,4,17,21,7,29,12,1,0,0],
    #[8,15,28,26,10,20,19,21,25,11,22,22,23,1,0],
    #[3,21,0,12,5,16,26,5,21,8,28,15,21,30,1]
  ]
  Matrix.of fun i j => (((A[i.val]?).getD #[])[j.val]?).getD 0

private def quarticRawList (k : Fin 15) : List QuartCoeff :=
  appendixListMul
    (appendixListPow pencilAppendixA0Coefficients (pencilAppendixQuarticExponent k).1)
    (appendixListPow [0,1] (pencilAppendixQuarticExponent k).2)

/-- Every row really represents the corresponding power a0^i t^j in the
literal polynomial quotient, not only a numerically invertible table. -/
theorem pencil_appendix_quartic_rows_represent_monomials (k : Fin 15) :
    pencilAppendixFieldValue (pencilAppendixQuarticRep k) =
      pencilAppendixFieldA0^(pencilAppendixQuarticExponent k).1 *
        pencilAppendixFieldT^(pencilAppendixQuarticExponent k).2 := by
  let g := pencilAppendixModCoefficients 31
  let c (j : Fin 15) := appendixListMinus (pencilAppendixQuarticRep j) (quarticRawList j)
  have h : ∀ j : Fin 15, appendixListTrim (appendixListMul g
      (appendixListCandidateQuotient (c j) g)) = appendixListTrim (c j) := by native_decide
  have e := pencil_appendix_field_value_eq_of_reduction _ _ (h k)
  simpa only [quarticRawList,pencilAppendixFieldValue,appendix_list_mul_sound,
    appendix_list_pow_sound, map_mul,map_pow,appendixListPoly, map_zero,map_one,
    mul_zero,add_zero,zero_add,mul_one,AdjoinRoot.mk_X,pencilAppendixFieldA0,
    pencilAppendixFieldT] using e

private theorem appendix_triangular_det_via_left_multiplier
    {R : Type} [CommRing R] {n : ℕ} (L M : Matrix (Fin n) (Fin n) R) (d : R)
    (lo : ∀ i j, i < j → L i j = 0) (up : ∀ i j, j < i → (L*M) i j = 0)
    (h1 : (∏ i, L i i) = 1) (hd : (∏ i, (L*M) i i) = d) : M.det = d := by
  have hL := (Matrix.det_of_lowerTriangular L lo).trans h1
  have hLM : (L*M).det = d := (Matrix.det_of_upperTriangular up).trans hd
  rw [Matrix.det_mul,hL,one_mul] at hLM
  exact hLM

/-- Exact manuscript determinant 9 mod 31. A triangular certificate avoids
native factorial-size determinant expansion. -/
theorem pencil_appendix_quartic_coefficient_det :
    pencilAppendixQuarticCoefficientMatrix.det = (9:QuartCoeff) :=
  appendix_triangular_det_via_left_multiplier pencilAppendixQuarticElimination
    pencilAppendixQuarticCoefficientMatrix 9
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

#print axioms pencil_appendix_quartic_rows_represent_monomials
#print axioms pencil_appendix_quartic_coefficient_det
end
end LeanSuite.PPTSlot
