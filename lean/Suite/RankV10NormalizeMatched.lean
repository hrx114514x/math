import Suite.RankV10SplitRow

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1300000

private theorem self_inner_after_row_removal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u x : E) (p : ℂ) (hp : ⟪u,x⟫_ℂ = p) :
    ⟪x-p • u,x-p • u⟫_ℂ =
      ⟪x,x⟫_ℂ + (star p*p)*(⟪u,u⟫_ℂ - 2) := by
  have hx : ⟪x,u⟫_ℂ = star p := by rw [←inner_conj_symm,hp]; rfl
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,hp,hx,
    starRingEnd_apply]
  ring

/-- Compatible crossed Gram deletion and a nonzero matched product
coordinate fix the two witness vectors to have the same norm, even
when that norm was not exposed by the witness constructor. -/
theorem matched_compatible_rows_equal_norm
    {A B F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    {C : A → B → F} {Cp : A → B → F'} (gram : CrossGram C Cp)
    (u : F) (up : F') (a : A → ℂ) (b : B → ℂ)
    (nonzero : ∃ i j, a i * b j ≠ 0)
    (row : ∀ i j, ⟪u,C i j⟫_ℂ = a i*b j)
    (rowp : ∀ i j, ⟪up,Cp i j⟫_ℂ = star (a i)*b j)
    (res : CrossGram (fun i j => C i j - (a i*b j) • u)
      (fun i j => Cp i j - (star (a i)*b j) • up)) :
    ‖u‖ = ‖up‖ := by
  obtain ⟨i,j,hne⟩ := nonzero
  have hh := res i i j j
  dsimp only at hh
  rw [self_inner_after_row_removal up _ _ (rowp i j),
    self_inner_after_row_removal u _ _ (row i j),gram i i j j] at hh
  have hc : star (star (a i) * b j) * (star (a i) * b j) =
      star (a i * b j) * (a i * b j) := by rw [star_mul,star_mul,star_star]; ring
  rw [hc] at hh
  have hg := add_left_cancel hh
  have hne' : star (a i*b j) ≠ 0 := by
    intro hz
    apply hne
    have he := congrArg star hz
    simpa only [star_star,star_zero] using he
  have hs : ⟪up,up⟫_ℂ = ⟪u,u⟫_ℂ :=
    sub_left_inj.mp (mul_left_cancel₀ (mul_ne_zero hne' hne) hg)
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hs
  have he : ‖up‖^2 = ‖u‖^2 := by exact_mod_cast hs
  nlinarith [norm_nonneg up, norm_nonneg u]

/-- Matched rows with compatible crossed residuals can be jointly
normalized while preserving the partial-conjugate pairing and nonzero
product. This is suitable for literal PPT cone subtraction. -/
theorem normalize_matched_compatible_rows
    {A B F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    {C : A → B → F} {Cp : A → B → F'} (gram : CrossGram C Cp)
    (u : F) (up : F') (a : A → ℂ) (b : B → ℂ)
    (nonzero : ∃ i j, a i * b j ≠ 0)
    (row : ∀ i j, ⟪u,C i j⟫_ℂ = a i*b j)
    (rowp : ∀ i j, ⟪up,Cp i j⟫_ℂ = star (a i)*b j)
    (res : CrossGram (fun i j => C i j - (a i*b j) • u)
      (fun i j => Cp i j - (star (a i)*b j) • up)) :
    ∃ (v : F) (vp : F') (a' : A → ℂ),
      ⟪v,v⟫_ℂ = 1 ∧ ⟪vp,vp⟫_ℂ = 1 ∧ (∃ i j, a' i * b j ≠ 0) ∧
      (∀ i j, ⟪v,C i j⟫_ℂ = a' i*b j) ∧
      (∀ i j, ⟪vp,Cp i j⟫_ℂ = star (a' i)*b j) := by
  have hnorm := matched_compatible_rows_equal_norm gram u up a b nonzero row rowp res
  obtain ⟨i,j,hij⟩ := nonzero
  have hu : u ≠ 0 := by intro h; exact hij (by simpa [h] using (row i j).symm)
  have hd : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let s : ℝ := ‖u‖⁻¹
  have hs : s * ‖u‖ = 1 := inv_mul_cancel₀ hd
  have hsp : s * ‖up‖ = 1 := hnorm ▸ hs
  have hp : 0 ≤ s := inv_nonneg.mpr (norm_nonneg _)
  let v := (s : ℂ) • u
  let vp := (s : ℂ) • up
  let a' (i : A) := (s : ℂ) * a i
  have hv : ‖v‖ = 1 := by
    change ‖s • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp,hs]
  have hvp : ‖vp‖ = 1 := by
    change ‖s • up‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp,hsp]
  refine ⟨v,vp,a',?_,?_,⟨i,j,?_⟩,?_,?_⟩
  · rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  · rw [inner_self_eq_norm_sq_to_K,hvp]; norm_num
  · change (s : ℂ)*a i*b j ≠ 0
    rw [mul_assoc]
    exact mul_ne_zero (by exact_mod_cast inv_ne_zero hd) hij
  · intro i j
    have hstar : star (s:ℂ) = (s:ℂ) := by simp
    simp only [v, a', inner_smul_left, starRingEnd_apply, hstar, row, mul_assoc]
  · intro i j
    have hstar : star (s:ℂ) = (s:ℂ) := by simp
    simp only [vp, a', inner_smul_left, starRingEnd_apply, star_mul,hstar,rowp,mul_assoc]
    ring

#print axioms matched_compatible_rows_equal_norm
#print axioms normalize_matched_compatible_rows
end PPTRank
