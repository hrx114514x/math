import Suite.RankV10AffineCoordinateBasisChange
import Suite.RankV10LinearBinaryPencilBasis
import Suite.RankV10PencilAffineJetBudget

namespace PPTRank
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 2400000

/-- Evaluation of the literal affine coordinate matrix recovers the
actual affine combination of the three slice maps. -/
theorem affine_coordinate_pencil_evaluates_to_slice
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (x : Fin 2 → ℂ) :
    (affineCoordinatePencil b f T U V).map (eval x) =
      LinearMap.toMatrix b f (T+x 0 • U+x 1 • V) := by
  apply Matrix.ext
  intro i j
  simp [affineCoordinatePencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]

private theorem eval_signed_minors_zero_iff_all_eval_minor_zero
    {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Fin 2) ℂ)) (x : Fin 2 → ℂ) :
    x ∈ zeroLocus (signedMaximalMinorIdeal A) ↔
      ∀ j : Fin (n+1), ((A.map (eval x)).submatrix j.succAbove id).det = 0 := by
  constructor
  · intro h j
    have ha : (-1 : MvPolynomial (Fin 2) ℂ)^(j:ℕ) * (A.submatrix j.succAbove id).det
        ∈ signedMaximalMinorIdeal A := Ideal.subset_span ⟨j,rfl⟩
    have he := h _ ha
    rw [map_mul,map_pow,map_neg,map_one,RingHom.map_det] at he
    change (-1:ℂ)^(j:ℕ) * ((A.map (eval x)).submatrix j.succAbove id).det = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · intro h
    change signedMaximalMinorIdeal A ≤ RingHom.ker (eval x)
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval x ((-1 : MvPolynomial (Fin 2) ℂ)^(j:ℕ) * (A.submatrix j.succAbove id).det) = 0
    rw [map_mul,map_pow,map_neg,map_one,RingHom.map_det]
    change (-1:ℂ)^(j:ℕ) * ((A.map (eval x)).submatrix j.succAbove id).det = 0
    rw [h,mul_zero]

/-- The actual polynomial scheme has exactly the points whose
evaluated slices have a nonzero kernel. -/
theorem affine_coordinate_pencil_zero_locus_iff_has_nonzero_slice_kernel
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    {n : ℕ} (b : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (x : Fin 2 → ℂ) :
    x ∈ zeroLocus (signedMaximalMinorIdeal (affineCoordinatePencil b f T U V)) ↔
      ∃ y : B, y ≠ 0 ∧ (T+x 0 • U+x 1 • V) y = 0 := by
  classical
  rw [eval_signed_minors_zero_iff_all_eval_minor_zero,affine_coordinate_pencil_evaluates_to_slice]
  let W := T+x 0 • U+x 1 • V
  constructor
  · intro h
    by_contra! h'
    have hi : Function.Injective W := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro y hy
      by_contra hn
      exact h' y hn hy
    obtain ⟨j,hj⟩ := injective_tall_matrix_has_actual_nonzero_maximal_minor _
      (matrix_of_injective_map_injective_mulVec b f W hi)
    exact hj (h j)
  · rintro ⟨y,hy,hz⟩ j
    by_contra hn
    let M := LinearMap.toMatrix b f W
    let P := M.submatrix j.succAbove id
    have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hn)
    have hp : P *ᵥ (b.equivFun y) = 0 := by
      have he := LinearMap.toMatrix_mulVec_repr b f W y
      rw [hz,map_zero] at he
      ext i
      exact congrFun he (j.succAbove i)
    have hp' : P *ᵥ (b.equivFun y) = P *ᵥ 0 := by rw [hp,Matrix.mulVec_zero]
    have hi : Function.Injective P.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hu
    exact hy (b.equivFun.injective (by simpa only [map_zero] using hi hp'))

/-- Actual nullity is preserved by the source and target coordinate
identifications used by the determinantal ideal. -/
theorem actual_slice_nullity_eq_matrix_nullity
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    {n m : ℕ} (b : Basis (Fin n) ℂ B) (f : Basis (Fin m) ℂ F) (W : B →ₗ[ℂ] F) :
    Module.finrank ℂ (LinearMap.ker W) =
      Module.finrank ℂ (LinearMap.ker (LinearMap.toMatrix b f W).mulVecLin) := by
  let K := LinearMap.ker (LinearMap.toMatrix b f W).mulVecLin
  have h : K.comap b.equivFun.toLinearMap = LinearMap.ker W := by
    ext y
    change (LinearMap.toMatrix b f W) *ᵥ b.equivFun y = 0 ↔ W y = 0
    have he := LinearMap.toMatrix_mulVec_repr b f W y
    rw [show (LinearMap.toMatrix b f W) *ᵥ b.equivFun y = f.equivFun (W y) from he]
    constructor
    · intro hy
      exact f.equivFun.injective (hy.trans f.equivFun.map_zero.symm)
    · intro hy
      rw [hy,map_zero]
  rw [← h]
  exact (b.equivFun.ofSubmodule' K).finrank_eq

#print axioms actual_slice_nullity_eq_matrix_nullity
#print axioms affine_coordinate_pencil_evaluates_to_slice
#print axioms affine_coordinate_pencil_zero_locus_iff_has_nonzero_slice_kernel
end PPTRank
