import Suite.Glue55Data
open scoped Matrix ComplexOrder BigOperators
namespace LeanSuite.Glue55
set_option maxHeartbeats 0
set_option maxRecDepth 8000

noncomputable def cq : ℚ →+* ℂ := Rat.castHom ℂ

theorem cast_transpose {n m : Nat} (L : Matrix (Fin n) (Fin m) ℚ) :
    Lᵀ.map cq = (L.map cq)ᴴ := by
  ext i j
  change (↑(L j i) : ℂ) = star (↑(L j i) : ℂ)
  simp

theorem cast_diag {r : Nat} (d : Fin r → ℚ) :
    (Matrix.diagonal d).map cq = Matrix.diagonal (fun i => cq (d i)) := by
  exact Matrix.diagonal_map (map_zero cq)

theorem rank_of_diag_factor {n r : Nat} (L : Matrix (Fin n) (Fin r) ℂ)
    (d : Fin r → ℂ) (W : Matrix (Fin r) (Fin n) ℂ) (hW : W * L = 1)
    (hd : ∀ i, d i ≠ 0) : (L * Matrix.diagonal d * Lᴴ).rank = r := by
  have hdiag : (Matrix.diagonal d).rank = r := by
    rw [Matrix.rank_of_isUnit (Matrix.diagonal d)]
    · simp
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  have hW' : Lᴴ * Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hW, Matrix.conjTranspose_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_mul_le_right _ _).trans_eq hdiag
  · have h : W * (L * Matrix.diagonal d * Lᴴ) * Wᴴ = Matrix.diagonal d := by
      calc
        _ = (W*L)*Matrix.diagonal d*(Lᴴ*Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hW, hW']
    calc
      r = (Matrix.diagonal d).rank := hdiag.symm
      _ = (W * (L * Matrix.diagonal d * Lᴴ) * Wᴴ).rank := congrArg Matrix.rank h.symm
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem check_one {n r : Nat} (M : Matrix (Fin n) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin r) ℚ) (d : Fin r → ℚ)
    (W : Matrix (Fin r) (Fin n) ℚ)
    (h : M = L*Matrix.diagonal d*Lᵀ) (hW : W*L=1) (hd : ∀ i, 0<d i) :
    (cq.mapMatrix M).PosSemidef ∧ (cq.mapMatrix M).rank = r := by
  rw [h]
  change ((L * Matrix.diagonal d * Lᵀ).map cq).PosSemidef ∧
    ((L * Matrix.diagonal d * Lᵀ).map cq).rank = r
  simp only [Matrix.map_mul]
  rw [cast_transpose, cast_diag]
  have h₁ : W.map cq * L.map cq = 1 := by
    change W.map cq * L.map cq = 1
    rw [← Matrix.map_mul,hW]
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply, h]
  refine ⟨?_, rank_of_diag_factor _ _ _ h₁ ?_⟩
  · have hpos : (Matrix.diagonal (fun i : Fin r => cq (d i))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by
        change (0 : ℂ) ≤ ((d i : ℚ) : ℂ)
        rw [← Complex.ofReal_ratCast, Complex.zero_le_real]
        exact Rat.cast_nonneg.mpr (hd i).le)
    exact hpos.mul_mul_conjTranspose_same (L.map cq)
  · intro i
    exact (map_ne_zero_iff cq (RingHom.injective cq)).mpr (hd i).ne'

theorem pt_map : ptLeft (cq.mapMatrix X) = cq.mapMatrix XP := by
  ext i j; rfl

theorem traceR_map : traceRight (cq.mapMatrix X) = cq.mapMatrix XA := by
  ext i j
  simp [traceRight, traceLeft, XA, XB, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]

theorem traceL_map : traceLeft (cq.mapMatrix X) = cq.mapMatrix XB := by
  ext i j
  simp [traceRight, traceLeft, XA, XB, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]

theorem trace_of_input : X.trace = 2073 := by native_decide

theorem traceC : (cq.mapMatrix X).trace = 2073 := by
  change (∑ i : Fin 25, cq (X i i)) = _
  rw [← map_sum]
  change cq X.trace = _
  rw [trace_of_input,map_ofNat]

/-- Exact PSD, PPT and the four ranks for the supplied 5x5 matrix.
No claim about extremality or the theorem in arbitrary dimensions. -/
theorem supplied_gluing_PPT_birank_and_local_rank :
    (cq.mapMatrix X).PosSemidef ∧ (cq.mapMatrix X).rank = 9 ∧
    (ptLeft (cq.mapMatrix X)).PosSemidef ∧ (ptLeft (cq.mapMatrix X)).rank = 9 ∧
    (traceRight (cq.mapMatrix X)).rank = 5 ∧ (traceLeft (cq.mapMatrix X)).rank = 5 ∧
    (cq.mapMatrix X).trace = 2073 := by
  have hx := check_one X LX DX WX X_factor X_left_inverse X_positive_diag
  have hp := check_one XP LXP DXP WXP XP_factor XP_left_inverse XP_positive_diag
  have ha := check_one XA LXA DXA WXA XA_factor XA_left_inverse XA_positive_diag
  have hb := check_one XB LXB DXB WXB XB_factor XB_left_inverse XB_positive_diag
  rw [pt_map, traceR_map, traceL_map]
  exact ⟨hx.1,hx.2,hp.1,hp.2,ha.2,hb.2,traceC⟩

#print axioms supplied_gluing_PPT_birank_and_local_rank
end LeanSuite.Glue55
