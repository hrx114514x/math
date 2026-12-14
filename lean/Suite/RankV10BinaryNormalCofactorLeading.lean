import Suite.RankV10AffineLeadingLayer
import Suite.RankV10BinaryPencilCofactors
import Suite.RankV10GradedCofactorMaps
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace PPTRank
open scoped Matrix Polynomial
open MvPolynomial
set_option maxHeartbeats 2000000

/-- The literal normal block as a homogeneous binary matrix. -/
noncomputable def homogeneousBinaryBlock {I J : Type*} (U V : Matrix I J ℂ) :
    Matrix I J (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun i j => C (U i j) * X 0 + C (V i j) * X 1

private theorem normal_block_homogeneous {I J : Type*} (U V : Matrix I J ℂ) (i : I) (j : J) :
    (homogeneousBinaryBlock U V i j).IsHomogeneous 1 := by
  apply IsHomogeneous.add
  · exact (isHomogeneous_C (σ := Fin 2) (U i j)).mul (isHomogeneous_X (R:=ℂ) (0 : Fin 2))
  · exact (isHomogeneous_C (σ := Fin 2) (V i j)).mul (isHomogeneous_X (R:=ℂ) (1 : Fin 2))

private noncomputable def restrictBinaryToAffineLine :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval (fun i => if i = 0 then 1 else Polynomial.X)

private theorem normal_block_restrict {I J : Type*} (U V : Matrix I J ℂ) :
    (homogeneousBinaryBlock U V).map restrictBinaryToAffineLine = affinePolynomialPencil U V := by
  apply Matrix.ext
  intro i j
  change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X)
    (C (U i j) * X 0 + C (V i j) * X 1) = Polynomial.C (U i j) + Polynomial.X * Polynomial.C (V i j)
  simp only [map_add,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,if_pos rfl,
    one_ne_zero,if_false,ite_true,mul_one,Polynomial.algebraMap_eq]
  ring

private theorem restrict_binary_cofactor {k : ℕ} (U V : Matrix (Fin (k+1)) (Fin k) ℂ)
    (j : Fin (k+1)) :
    restrictBinaryToAffineLine (signedTallMaximalMinors (homogeneousBinaryBlock U V) j) =
      signedTallMaximalMinors (affinePolynomialPencil U V) j := by
  unfold signedTallMaximalMinors
  rw [map_mul,map_pow,map_neg,map_one]
  change _ * restrictBinaryToAffineLine.toRingHom _ = _
  rw [RingHom.map_det]
  have he : ((homogeneousBinaryBlock U V).submatrix j.succAbove id).map
      restrictBinaryToAffineLine = ((homogeneousBinaryBlock U V).map restrictBinaryToAffineLine).submatrix j.succAbove id :=
    rfl
  change _ * (((homogeneousBinaryBlock U V).submatrix j.succAbove id).map
      restrictBinaryToAffineLine).det = _
  rw [he,normal_block_restrict]

/-- Independence of the actual univariate coefficients of the normal
pencil gives leading-generation of the two-variable origin power.
The minors in the conclusion are those of the literal homogeneous
normal block, with no separately chosen leading-polynomial family. -/
theorem normal_cofactors_span_origin_leading_layer
    {k : ℕ} (U V : Matrix (Fin (k+1)) (Fin k) ℂ)
    (I : Ideal (MvPolynomial (Fin 2) ℂ))
    (hi : LinearIndependent ℂ (fun i j : Fin (k+1) =>
      (signedTallMaximalMinors (affinePolynomialPencil U V) j).coeff i))
    (hMem : ∀ j, signedTallMaximalMinors (homogeneousBinaryBlock U V) j ∈
      I ⊔ (affineJetPointIdeal 0)^(k+1)) :
    (affineJetPointIdeal (0 : Fin 2 → ℂ))^k ≤ I ⊔ (affineJetPointIdeal 0)^(k+1) := by
  classical
  let P := homogeneousBinaryBlock U V
  have hh (j : Fin (k+1)) : (signedTallMaximalMinors P j).IsHomogeneous k := by
    have hs : ((-1 : MvPolynomial (Fin 2) ℂ)^(j:ℕ)).IsHomogeneous 0 := by
      simpa only [map_pow,map_neg,map_one] using (isHomogeneous_C (σ := Fin 2) ((-1:ℂ)^(j:ℕ)))
    have hd := determinant_of_homogeneous_linear_forms (P.submatrix j.succAbove id)
      (fun i l => normal_block_homogeneous U V (j.succAbove i) l)
    simpa only [signedTallMaximalMinors,zero_add] using hs.mul hd
  let p (j : Fin (k+1)) : homogeneousSubmodule (Fin 2) ℂ k := ⟨_,hh j⟩
  let E : homogeneousSubmodule (Fin 2) ℂ k →ₗ[ℂ] (Fin (k+1) → ℂ) :=
    LinearMap.pi fun i => (Polynomial.lcoeff ℂ i).comp
      (restrictBinaryToAffineLine.toLinearMap.comp (homogeneousSubmodule (Fin 2) ℂ k).subtype)
  have he (j : Fin (k+1)) :
      (E ∘ p) j = fun i : Fin (k+1) => (signedTallMaximalMinors (affinePolynomialPencil U V) j).coeff i := by
    funext i
    change (restrictBinaryToAffineLine (signedTallMaximalMinors P j)).coeff i = _
    rw [restrict_binary_cofactor]
  have hp : LinearIndependent ℂ p := LinearIndependent.of_comp E (by
    rw [show E ∘ p = _ from funext he]
    let M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := Matrix.of fun i j =>
      (signedTallMaximalMinors (affinePolynomialPencil U V) j).coeff i
    have hh : LinearIndependent ℂ M.row := hi
    exact Matrix.linearIndependent_cols_iff_isUnit.mpr (Matrix.linearIndependent_rows_iff_isUnit.mp hh))
  exact origin_ideal_power_le_sup_of_independent_leading_forms I k p hp hMem

#print axioms normal_cofactors_span_origin_leading_layer
end PPTRank
