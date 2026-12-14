import Suite.RankV10AffineDeterminantalLength
import Suite.RankV10AffineCoordinateBasisChange
import Suite.RankV10TallInjectiveHasMaximalMinor
import Suite.RankV10LinearBinaryPencilBasis

namespace PPTRank
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 2200000

/-- Homogenization of the literal affine coordinate matrix. -/
noncomputable def chartHomogeneousPencil
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) :
    Matrix J I (MvPolynomial (Option (Fin 2)) ℂ) :=
  (X none : MvPolynomial (Option (Fin 2)) ℂ) • (LinearMap.toMatrix b f T).map (C (σ := Option (Fin 2))) +
    (X (some (0:Fin 2)) : MvPolynomial (Option (Fin 2)) ℂ) • (LinearMap.toMatrix b f U).map (C (σ := Option (Fin 2))) +
    (X (some (1:Fin 2)) : MvPolynomial (Option (Fin 2)) ℂ) • (LinearMap.toMatrix b f V).map (C (σ := Option (Fin 2)))

theorem chart_homogeneous_pencil_degree
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (i : J) (j : I) :
    (chartHomogeneousPencil b f T U V i j).IsHomogeneous 1 := by
  simp only [chartHomogeneousPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  apply IsHomogeneous.add
  · apply IsHomogeneous.add
    · exact (isHomogeneous_X (R:=ℂ) (none : Option (Fin 2))).mul (isHomogeneous_C _ _)
    · exact (isHomogeneous_X (R:=ℂ) (some (0 : Fin 2))).mul (isHomogeneous_C _ _)
  · exact (isHomogeneous_X (R:=ℂ) (some (1 : Fin 2))).mul (isHomogeneous_C _ _)

theorem chart_homogeneous_pencil_dehomogenizes
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) :
    (chartHomogeneousPencil b f T U V).map dehomAtOne = affineCoordinatePencil b f T U V := by
  apply Matrix.ext
  intro i j
  simp only [chartHomogeneousPencil,affineCoordinatePencil,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,map_add,map_mul,dehomAtOne,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X']
  simp [Option.elim']

theorem chart_homogeneous_pencil_eval
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (z : Option (Fin 2) → ℂ) :
    (chartHomogeneousPencil b f T U V).map (eval z) =
      LinearMap.toMatrix b f (z none • T + z (some 0) • U + z (some 1) • V) := by
  apply Matrix.ext
  intro i j
  simp [chartHomogeneousPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]

theorem chart_at_infinity_injective_implies_minor_nonzero
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    {n : ℕ} (b : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F)
    (h : ∀ r s : ℂ, (r ≠ 0 ∨ s ≠ 0) → Function.Injective (r • U + s • V)) :
    ∀ z : Option (Fin 2) → ℂ, z none = 0 → z ≠ 0 →
      ∃ j : Fin (n+1), eval z ((chartHomogeneousPencil b f T U V).submatrix j.succAbove id).det ≠ 0 := by
  intro z hz hz'
  have hz'' : z (some 0) ≠ 0 ∨ z (some 1) ≠ 0 := by
    by_contra! he
    apply hz'
    funext i
    rcases i with _ | i
    · exact hz
    · fin_cases i
      · exact he.1
      · exact he.2
  obtain ⟨j,hj⟩ := injective_tall_matrix_has_actual_nonzero_maximal_minor _
    (matrix_of_injective_map_injective_mulVec b f _ (h _ _ hz''))
  refine ⟨j,?_⟩
  rw [RingHom.map_det]
  change (((chartHomogeneousPencil b f T U V).map (eval z)).submatrix j.succAbove id).det ≠ 0
  rwa [chart_homogeneous_pencil_eval,hz,zero_smul,zero_add]

#print axioms chart_homogeneous_pencil_degree
#print axioms chart_homogeneous_pencil_dehomogenizes
#print axioms chart_homogeneous_pencil_eval
#print axioms chart_at_infinity_injective_implies_minor_nonzero
end PPTRank
