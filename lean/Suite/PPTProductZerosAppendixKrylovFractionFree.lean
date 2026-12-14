import Suite.PPTProductZerosAppendixPencilRealRoots
import Mathlib.LinearAlgebra.Matrix.Block

open scoped Matrix BigOperators
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 400000

def pencilAppendixKrylovRates : Fin 5 → ℤ := ![2,4,8,16,32]

def pencilAppendixKrylovH (t : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.diagonal (fun i => pencilAppendixKrylovRates i ^ 2 + t*pencilAppendixKrylovRates i+1)
    - Matrix.of (fun _ _ => 1)

def pencilAppendixKrylovAt (t : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => ((fun k => t-pencilAppendixKrylovRates k) ᵥ* (pencilAppendixKrylovH t)^i.val) j

def pencilAppendixKrylovVandermonde : ℤ :=
  Finset.prod ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2))
    (fun p => pencilAppendixKrylovRates p.2-pencilAppendixKrylovRates p.1)

/-- Exact fraction-free determinant certificate: two small triangular tests
and a nonzero row multiplier replace native evaluation of determinants. -/
theorem appendix_fraction_free_triangular_certificate {n : ℕ}
    (L K : Matrix (Fin n) (Fin n) ℤ) (z : ℤ)
    (lower : ∀ i j, i < j → L i j = 0)
    (upper : ∀ i j, j < i → (L*K) i j = 0)
    (nz : (∏ i, L i i) ≠ 0)
    (h : (∏ i, (L*K) i i) = (∏ i, L i i)*z) : K.det = z := by
  have LL := Matrix.det_of_lowerTriangular L lower
  have LU : (L*K).det = ∏ i, (L*K) i i := Matrix.det_of_upperTriangular upper
  rw [Matrix.det_mul, LL, h] at LU
  exact mul_left_cancel₀ nz LU

private def appendixKrylovElimination0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,0,0,0; 26,1,0,0,0; 538464,-18911,55,0,0;
    -60910262400,2474795027,-29615414,24803,0;
    88669157010971520,-3848814882011621,56533668017311,-206566907983,156371477]

private def appendixKrylovElimination1 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,0,0,0; 50,1,0,0,0; 173054,-6291,13,0,0;
    -86323918758,3757033573,-41040224,35353,0;
    1674929545832511570,-78474159603512113,1059757238670895,-3613637057147,2581317803]

theorem pencil_appendix_krylov_det_zero :
    (pencilAppendixKrylovAt 0).det =
      pencilAppendixKrylovVandermonde * pencilAppendixEval (0 : ℤ) pencilAppendixCoefficients :=
  appendix_fraction_free_triangular_certificate appendixKrylovElimination0 _ _
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

theorem pencil_appendix_krylov_det_one :
    (pencilAppendixKrylovAt 1).det =
      pencilAppendixKrylovVandermonde * pencilAppendixEval (1 : ℤ) pencilAppendixCoefficients :=
  appendix_fraction_free_triangular_certificate appendixKrylovElimination1 _ _
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

#print axioms pencil_appendix_krylov_det_zero
#print axioms pencil_appendix_krylov_det_one
end LeanSuite.PPTSlot

