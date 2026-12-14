import Suite.PPTLinks
import Suite.PPTStateRank

open scoped Matrix BigOperators
namespace LeanSuite
open PPTLinks
local notation "cq" => PPTStateCertificate.cq

private theorem exact_rectangular_ldl_rank {X : Type} [Fintype X] [DecidableEq X]
    {m : ℕ} (J : Matrix X X ℚ) (U : Matrix X (Fin m) ℚ) (d : Fin m → ℚ)
    (p : Fin m → X) (hJ : U * Matrix.diagonal d * Uᵀ = J)
    (hdiag : ∀ i, U (p i) i = 1) (htri : ∀ i j, i < j → U (p i) j = 0)
    (hd : ∀ i, d i ≠ 0) : (J.map cq).rank = m := by
  classical
  let V := U.map cq
  let D := Matrix.diagonal (fun i => cq (d i))
  let S : Matrix (Fin m) X ℂ := Matrix.of fun i j => if p i = j then 1 else 0
  let T := S * V
  have ht (i j) : T i j = cq (U (p i) j) := by
    simp [T, S, V, Matrix.mul_apply, Matrix.map_apply]
  have hdet : T.det = 1 := by
    rw [Matrix.det_of_lowerTriangular T]
    · simp [ht, hdiag]
    · exact fun i j hij => by rw [ht, htri i j hij, map_zero]
  let W := T⁻¹ * S
  have hW : W * V = 1 := by
    rw [show W * V = T⁻¹ * T by simp only [W, T, Matrix.mul_assoc]]
    exact Matrix.nonsing_inv_mul T (hdet ▸ isUnit_one)
  have hWt : Vᵀ * Wᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hW
  have hC : J.map cq = V * D * Vᵀ := by
    rw [← hJ, Matrix.map_mul, Matrix.map_mul]
    congr 1
    · congr 1
      exact Matrix.diagonal_map (map_zero cq)
  have hD : D.rank = m := by
    dsimp [D]
    rw [Matrix.rank_diagonal]
    let e : {i : Fin m // cq (d i) ≠ 0} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, fun z => hd i ((RingHom.injective cq) (z.trans (map_zero cq).symm))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa using Fintype.card_congr e
  have hrecover : W * (J.map cq) * Wᵀ = D := by
    rw [hC, ← Matrix.mul_assoc W (V * D) Vᵀ, Matrix.mul_assoc (W * (V * D)) Vᵀ Wᵀ,
      ← Matrix.mul_assoc W V D, hW, hWt, Matrix.one_mul, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rw [hC]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (V * D))
  · rw [← hD, ← hrecover]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private def pivotRow {n : ℕ} (t : ℕ) (h : t < n*10) : Fin n × Fin 10 :=
  (⟨t / 10, by omega⟩, ⟨t % 10, by omega⟩)

private def pivotF (i : Fin 15) : A × B :=
  pivotRow (if i.val < 14 then i.val else 20) (by split <;> omega)
private def pivotG (i : Fin 20) : B × B :=
  pivotRow (#[0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,17,20,21,24,30][i.val]?.getD 0)
    ((show ∀ i : Fin 20, (#[0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,17,20,21,24,30][i.val]?.getD 0) < 10*10 from by native_decide) i)

theorem product_zeros_appendix_link1_rank : FC.rank = 15 :=
  exact_rectangular_ldl_rank FQ LQ DQ pivotF link1_ldl
    (by native_decide) (by native_decide) (by native_decide)

theorem product_zeros_appendix_link2_rank : GC.rank = 20 :=
  exact_rectangular_ldl_rank GQ RQ EQ pivotG link2_ldl
    (by native_decide) (by native_decide) (by native_decide)

theorem product_zeros_appendix_exact_ranks :
    PPTStateCertificate.stateC.rank = 45 ∧ FC.rank = 15 ∧ GC.rank = 20 :=
  ⟨PPTStateCertificate.state_rank, product_zeros_appendix_link1_rank,
    product_zeros_appendix_link2_rank⟩

#print axioms product_zeros_appendix_exact_ranks

end LeanSuite
