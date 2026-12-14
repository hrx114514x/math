import Suite.RankGram

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1100000

/-- For the actual crossed Gram matrices, conjugate-linear dependence
of the primed output on the first parameter is forced by the crossed
identities and the original bilinear family's linearity. No extra
semilinearity hypothesis is needed. -/
theorem primed_sub_and_conj_smul_of_crossgram
    {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp) :
    (∀ x z b, Cp (x-z) b = Cp x b - Cp z b) ∧
      (∀ (c:ℂ) x b, Cp (c • x) b = star c • Cp x b) := by
  constructor
  · intro x z b
    let d := Cp (x-z) b - (Cp x b - Cp z b)
    have h (y w) : ⟪Cp y w,d⟫_ℂ = 0 := by
      dsimp only [d]
      rw [inner_sub_right,inner_sub_right,gram y (x-z) w b,gram y x w b,gram y z w b]
      dsimp only
      rw [map_sub,LinearMap.sub_apply,inner_sub_left,sub_self]
    have hd : d=0 := by
      apply (@inner_self_eq_zero ℂ _ _ _ _).mp
      change ⟪Cp (x-z) b - (Cp x b - Cp z b),d⟫_ℂ = 0
      simp only [inner_sub_left,h,sub_self]
    exact sub_eq_zero.mp hd
  · intro c x b
    let d := Cp (c • x) b - star c • Cp x b
    have h (y w) : ⟪Cp y w,d⟫_ℂ = 0 := by
      dsimp only [d]
      rw [inner_sub_right,inner_smul_right,gram y (c • x) w b,gram y x w b]
      dsimp only
      rw [map_smul,LinearMap.smul_apply,inner_smul_left,starRingEnd_apply,sub_self]
    have hd : d=0 := by
      apply (@inner_self_eq_zero ℂ _ _ _ _).mp
      change ⟪Cp (c • x) b - star c • Cp x b,d⟫_ℂ = 0
      simp only [inner_sub_left,inner_smul_left,h,mul_zero,sub_self]
    exact sub_eq_zero.mp hd

#print axioms primed_sub_and_conj_smul_of_crossgram
end PPTRank
