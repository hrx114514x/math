import Mathlib.Analysis.InnerProductSpace.Basic

namespace PPTRank
open scoped InnerProductSpace ComplexOrder

variable {B E E' : Type*}
  [AddCommGroup B] [Module ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

noncomputable def signedBlockNorm (M : B →ₗ[ℂ] E) (N : B →ₗ[ℂ] E') (x : B) : ℝ :=
  ‖M x‖^2 - ‖N x‖^2

/-- At rank-one unprimed residual, a negative direction consumes the
entire residual coordinate. A disjoint block receives a sharp strictly
positive penalty unless its residual coordinate vanishes. -/
theorem one_residual_other_block_sharp_penalty
    (M : B →ₗ[ℂ] E) (N : B →ₗ[ℂ] E') (r : B →ₗ[ℂ] ℂ)
    (positive : ∀ b, 0 ≤ signedBlockNorm M N b + ‖r b‖^2)
    {x y : B}
    (neg : signedBlockNorm M N x < 0)
    (orthM : ⟪M y, M x⟫_ℂ = 0) (orthN : ⟪N y, N x⟫_ℂ = 0) :
    r x ≠ 0 ∧ -signedBlockNorm M N x * ‖r y / r x‖^2 ≤ signedBlockNorm M N y := by
  have hx : r x ≠ 0 := by
    intro H
    have P := positive x
    rw [H,norm_zero,zero_pow (by decide),add_zero] at P
    exact (not_lt_of_ge P) neg
  let c := -(r y / r x)
  have hr : r (y+c•x) = 0 := by
    rw [map_add,map_smul,smul_eq_mul]
    dsimp only [c]
    rw [neg_mul,div_mul_cancel₀ _ hx,add_neg_cancel]
  have E (c : ℂ) : signedBlockNorm M N (y+c•x) =
      signedBlockNorm M N y + ‖c‖^2 * signedBlockNorm M N x := by
    have m0 : ⟪M y,c • M x⟫_ℂ = 0 := by
      rw [inner_smul_right,orthM,mul_zero]
    have n0 : ⟪N y,c • N x⟫_ℂ = 0 := by
      rw [inner_smul_right,orthN,mul_zero]
    simp only [signedBlockNorm,map_add,map_smul,pow_two]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ m0,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ n0]
    simp only [norm_smul,mul_pow]
    ring
  have H := positive (y+c•x)
  rw [hr,norm_zero,zero_pow (by decide),add_zero,E] at H
  change 0 ≤ signedBlockNorm M N y + ‖-(r y / r x)‖^2 * signedBlockNorm M N x at H
  rw [norm_neg] at H
  exact ⟨hx,by linarith only [H]⟩

theorem one_residual_other_block_nonnegative_zero_forces_residual_zero
    (M : B →ₗ[ℂ] E) (N : B →ₗ[ℂ] E') (r : B →ₗ[ℂ] ℂ)
    (positive : ∀ b, 0 ≤ signedBlockNorm M N b + ‖r b‖^2)
    {x y : B}
    (neg : signedBlockNorm M N x < 0)
    (orthM : ⟪M y, M x⟫_ℂ = 0) (orthN : ⟪N y, N x⟫_ℂ = 0) :
    0 ≤ signedBlockNorm M N y ∧
      (signedBlockNorm M N y = 0 → r y = 0) := by
  obtain ⟨hx,B⟩ := one_residual_other_block_sharp_penalty M N r positive neg orthM orthN
  refine ⟨(mul_nonneg (neg_nonneg.mpr neg.le) (sq_nonneg _)).trans B,?_⟩
  intro hz
  by_contra! h
  have p : 0 < ‖r y / r x‖ := norm_pos_iff.mpr (div_ne_zero h hx)
  have Q := mul_pos (neg_pos.mpr neg) (pow_pos p 2)
  exact (lt_irrefl 0) ((Q.trans_le B).trans_eq hz)

end PPTRank

#print axioms PPTRank.one_residual_other_block_sharp_penalty
#print axioms PPTRank.one_residual_other_block_nonnegative_zero_forces_residual_zero
