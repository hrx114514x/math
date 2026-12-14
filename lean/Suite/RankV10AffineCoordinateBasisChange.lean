import Suite.RankV10ActualPencilPivotBases
import Suite.RankV10AffineJetTranslation

namespace PPTRank
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 2500000

/-- Coordinate form of an actual two-direction affine linear pencil. -/
noncomputable def affineCoordinatePencil
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) :
    Matrix J I (MvPolynomial (Fin 2) ℂ) :=
  (LinearMap.toMatrix b f T).map (C (σ := Fin 2)) +
    (X (0:Fin 2) : MvPolynomial (Fin 2) ℂ) • (LinearMap.toMatrix b f U).map (C (σ := Fin 2)) +
    (X (1:Fin 2) : MvPolynomial (Fin 2) ℂ) • (LinearMap.toMatrix b f V).map (C (σ := Fin 2))

/-- Constant changes of coordinates commute with all three coefficient
maps of the literal pencil, not only with its matrix at the origin. -/
theorem affine_pencil_change_bases
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b b' : Basis I ℂ B) (f f' : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) :
    (f'.toMatrix f).map (C (σ := Fin 2)) * affineCoordinatePencil b f T U V * (b.toMatrix b').map (C (σ := Fin 2)) =
      affineCoordinatePencil b' f' T U V := by
  let c : ℂ →+* MvPolynomial (Fin 2) ℂ := C
  have hc (W : B →ₗ[ℂ] F) :
      (f'.toMatrix f).map c * (LinearMap.toMatrix b f W).map c * (b.toMatrix b').map c =
        (LinearMap.toMatrix b' f' W).map c := by
    rw [← Matrix.map_mul,← Matrix.map_mul,basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  unfold affineCoordinatePencil
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,show (C : ℂ →+* MvPolynomial (Fin 2) ℂ) = c from rfl,hc]

/-- Translation by the evaluated point makes the constant coefficient
the actual evaluated slice; the two normal directions are unchanged. -/
theorem affine_pencil_translate_input
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (x : Fin 2 → ℂ) :
    (affineCoordinatePencil b f T U V).map (affinePolynomialTranslation x) =
      affineCoordinatePencil b f (T + x 0 • U + x 1 • V) U V := by
  apply Matrix.ext
  intro i j
  have h (l : Fin 2) : affinePolynomialTranslation x (X l : MvPolynomial (Fin 2) ℂ) =
      X l + C (x l) := by simp [affinePolynomialTranslation]
  have hC (z : ℂ) : affinePolynomialTranslation x (C z : MvPolynomial (Fin 2) ℂ) = C z := by simp [affinePolynomialTranslation]
  simp only [affineCoordinatePencil,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_smul,map_mul,h,hC]
  simp only [LinearMap.toMatrix_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,map_mul]
  ring

#print axioms affine_pencil_change_bases
#print axioms affine_pencil_translate_input
end PPTRank
