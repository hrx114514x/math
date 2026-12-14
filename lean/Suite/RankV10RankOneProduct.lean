import Suite.RankV10SplitRow

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1700000

/-- A genuine second-direction rank-one slice forces matched product
rows. The proof extracts the rows from the actual crossed Gram
identity and orthogonality of every product zero. Only the conjugate
linearity of the primed first input is used, not a theorem about
PPT separability. -/
theorem rank_one_second_slice_gives_matched_product_rows
    {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (conjSub : ∀ x z y, Cp (x-z) y = Cp x y - Cp z y)
    (conjSMul : ∀ (c:ℂ) x y, Cp (c • x) y = star c • Cp x y)
    (a₀ : A) (b₀ : B) (lam : A →ₗ[ℂ] ℂ) (normOld : lam a₀ = 1)
    (baseNZ : C a₀ b₀ ≠ 0)
    (rankOne : ∀ a, C a b₀ = lam a • C a₀ b₀) :
    ∃ (u : F) (up : F') (r : B → ℂ), ⟪u,u⟫_ℂ = 1 ∧ ⟪up,up⟫_ℂ = 1 ∧
      r b₀ ≠ 0 ∧
      (∀ a b, ⟪u, C a b⟫_ℂ = lam a * r b) ∧
      (∀ a b, ⟪up, Cp a b⟫_ℂ = star (lam a) * r b) ∧
      CrossGram (fun a b => C a b - (lam a * r b) • u)
        (fun a b => Cp a b - (star (lam a) * r b) • up) := by
  let e := C a₀ b₀
  let ep := Cp a₀ b₀
  have heNorm : ‖ep‖ = ‖e‖ := by
    have he := gram a₀ a₀ b₀ b₀
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
    have hs : ‖ep‖^2 = ‖e‖^2 := by exact_mod_cast he
    nlinarith [norm_nonneg ep,norm_nonneg e]
  have hen : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr baseNZ
  let s : ℝ := ‖e‖⁻¹
  let u := (s:ℂ) • e
  let up := (s:ℂ) • ep
  have hstar : star (s:ℂ) = (s:ℂ) := by simp
  have hs : s * ‖e‖ = 1 := inv_mul_cancel₀ hen
  have hsp : s*‖ep‖=1 := by rw [heNorm,hs]
  have hu : ‖u‖ = 1 := by
    change ‖s • e‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),hs]
  have hup : ‖up‖ = 1 := by
    change ‖s • ep‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),hsp]
  have hUnit : ⟪u,u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  have hUnitp : ⟪up,up⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hup]; norm_num
  let r (b : B) := ⟪u,C a₀ b⟫_ℂ
  have hsame (b : B) : ⟪up,Cp a₀ b⟫_ℂ = r b := by
    have h := gram a₀ a₀ b₀ b
    change ⟪ep,Cp a₀ b⟫_ℂ = ⟪e,C a₀ b⟫_ℂ at h
    simp only [up,u,r,inner_smul_left,starRingEnd_apply,h]
  have hr0 : r b₀ ≠ 0 := by
    intro hz
    change ⟪(s:ℂ) • e,e⟫_ℂ = 0 at hz
    rw [inner_smul_left,starRingEnd_apply,hstar] at hz
    have hsn : (s:ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hen
    exact baseNZ ((@inner_self_eq_zero ℂ _ _ _ _).mp ((mul_eq_zero.mp hz).resolve_left hsn))
  have roPair (a : A) (b : B) :
      ⟪u,C a b⟫_ℂ = lam a * r b ∧
        ⟪up,Cp a b⟫_ℂ = star (lam a) * r b := by
    let a' := a - lam a • a₀
    have hzero : C a' b₀ = 0 := by
      change C (a - lam a • a₀) b₀ = 0
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,rankOne,sub_self]
    have ho := orthog_of_product_zero gram hzero a₀ b
    have hol : ⟪u,C a' b⟫_ℂ = 0 := by
      have h := ho.1
      rw [← inner_conj_symm] at h
      have hh := congrArg star h
      change star (star ⟪e,C a' b⟫_ℂ) = star (0:ℂ) at hh
      simp only [star_star,star_zero] at hh
      simp only [u,inner_smul_left,hh,mul_zero]
    have hor : ⟪up,Cp a' b⟫_ℂ = 0 := by
      have h := ho.2
      rw [← inner_conj_symm] at h
      have hh := congrArg star h
      change star (star ⟪ep,Cp a' b⟫_ℂ) = star (0:ℂ) at hh
      simp only [star_star,star_zero] at hh
      simp only [up,inner_smul_left,hh,mul_zero]
    constructor
    · change ⟪u,C (a - lam a • a₀) b⟫_ℂ = 0 at hol
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,
        inner_smul_right,sub_eq_zero] at hol
      exact hol
    · change ⟪up,Cp (a - lam a • a₀) b⟫_ℂ = 0 at hor
      rw [conjSub,conjSMul,inner_sub_right,inner_smul_right,hsame,sub_eq_zero] at hor
      exact hor
  refine ⟨u,up,r,hUnit,hUnitp,hr0,fun a b => (roPair a b).1,fun a b => (roPair a b).2,?_⟩
  exact matched_product_row_split gram _ _ hUnit hUnitp lam r
    (fun a b => (roPair a b).1) (fun a b => (roPair a b).2)

#print axioms rank_one_second_slice_gives_matched_product_rows
end PPTRank
