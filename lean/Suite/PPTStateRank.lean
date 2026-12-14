import Suite.PPTStateCertificate
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block

set_option maxRecDepth 20000
open scoped Matrix BigOperators
namespace PPTStateCertificate

private def completed : Matrix I I ℚ :=
  Matrix.of fun i j => if i = j then 1 else lowerQ i j

private theorem diag_kept (i : I) : completed i i * diagQ i = lowerQ i i * diagQ i := by
  exact (show ∀ i, completed i i * diagQ i = lowerQ i i * diagQ i from by native_decide) i

private theorem upper_zero (i j : I) (h : i < j) : completed i j = 0 := by
  exact (show ∀ i j, i < j → completed i j = 0 from by native_decide) i j h

private theorem completed_det : completed.det = 1 := by
  rw [Matrix.det_of_lowerTriangular completed (fun i j h => upper_zero i j h)]
  simp [completed]

private theorem completed_factor : completed * Matrix.diagonal diagQ * completedᵀ = stateQ := by
  have hL : completed * Matrix.diagonal diagQ = lowerQ * Matrix.diagonal diagQ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    by_cases h : i = j
    · subst j
      exact diag_kept i
    · simp [completed,h]
  have hR := congrArg Matrix.transpose hL
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose] at hR
  calc
    _ = completed * (Matrix.diagonal diagQ * completedᵀ) := by rw [Matrix.mul_assoc]
    _ = completed * (Matrix.diagonal diagQ * lowerQᵀ) := by rw [hR]
    _ = lowerQ * Matrix.diagonal diagQ * lowerQᵀ := by rw [← Matrix.mul_assoc, hL]
    _ = _ := exact_ldl

private theorem nonzero_pivots : Fintype.card {i : I // diagQ i ≠ 0} = 45 := by native_decide

attribute [local irreducible] completed cq
set_option maxHeartbeats 1500000

private theorem cast_det_one {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℚ) (h : M.det = 1) : (cq.mapMatrix M).det = 1 :=
  (RingHom.map_det cq M).symm.trans ((congrArg cq h).trans (map_one cq))

private theorem rank_cast_ldl {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℚ) (w : n → ℚ) (hq : B * Matrix.diagonal w * Bᵀ = A)
    (hb : B.det = 1) : (cq.mapMatrix A).rank = Fintype.card {i : n // w i ≠ 0} := by
  classical
  let L := cq.mapMatrix B
  let T := cq.mapMatrix Bᵀ
  let D := Matrix.diagonal (fun i => cq (w i))
  have hd : cq.mapMatrix (Matrix.diagonal w) = D := Matrix.diagonal_map (map_zero cq)
  have hC : cq.mapMatrix A = L * D * T := by rw [← hq, map_mul, map_mul, hd]
  have hdet1 : L.det = 1 := cast_det_one B hb
  have hdet2 : T.det = 1 := cast_det_one Bᵀ ((Matrix.det_transpose B).trans hb)
  rw [hC, Matrix.rank_mul_eq_left_of_isUnit_det T _ (hdet2 ▸ isUnit_one),
    Matrix.rank_mul_eq_right_of_isUnit_det L D (hdet1 ▸ isUnit_one),
    Matrix.rank_diagonal]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivProp
  funext i
  exact propext (map_ne_zero_iff cq (RingHom.injective cq))

/-- Complex rank of the exact 60-by-60 supplied 6-by-10 state, using a
unit-lower-triangular completion that only modifies zero-pivot columns. -/
theorem state_rank : stateC.rank = 45 :=
  (rank_cast_ldl stateQ completed diagQ completed_factor completed_det).trans nonzero_pivots

theorem state_right_birank : stateC.rank = 45 ∧ (partialRight stateC).rank = 45 :=
  ⟨state_rank, state_fixed.symm ▸ state_rank⟩

#print axioms state_right_birank

end PPTStateCertificate
