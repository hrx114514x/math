import Suite.RankResidualShift

namespace PPTRank
open scoped InnerProductSpace

/-- At full inherited surplus (s(U)=d), the actual shifted orthogonal
residual vanishes pointwise. Thus even one projected negative test is
impossible, without assuming a full external-block decomposition or
simultaneously diagonalizing normal families. -/
theorem no_negative_test_at_full_surplus
    {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (full : ∀ y, (∀ a, C a y = 0) → y = 0)
    (U : Submodule ℂ A) (Sp : Submodule ℂ F') (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d)
    (saturated : surplus C U = d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (h : A) (shift : B →ₗ[ℂ] V),
      Function.Injective (C h) ∧
      ∀ b : B,
         ‖Sp.orthogonalProjection (Cp h (b - (shift b : B)))‖^2 ≤
         ‖S.orthogonalProjection (C h (b - (shift b : B)))‖^2 := by
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  obtain ⟨h, shift, R, hi, hR, hdim⟩ := actual_rank_residual_shift C Cp gram full U d dimE
  have hzdim : Module.finrank ℂ R = 0 := by omega
  have hzR := Submodule.finrank_eq_zero.mp hzdim
  refine ⟨h,shift,hi,?_⟩
  intro b
  let z := b - (shift b : B)
  have hz : Sᗮ.orthogonalProjection (C h z) = 0 := by
    have hb := hR b
    rw [hzR] at hb
    exact (Submodule.mem_bot ℂ).mp hb
  have q := gram h h z z
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at q
  have hq : ‖Cp h z‖^2 = ‖C h z‖^2 := by exact_mod_cast q
  have hl := Submodule.norm_sq_eq_add_norm_sq_projection (Cp h z) Sp
  have hr := Submodule.norm_sq_eq_add_norm_sq_projection (C h z) S
  rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hr
  change ‖Sp.orthogonalProjection (Cp h z)‖^2 ≤ ‖S.orthogonalProjection (C h z)‖^2
  rw [← hr, ← hq, hl]
  exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms no_negative_test_at_full_surplus
end PPTRank
