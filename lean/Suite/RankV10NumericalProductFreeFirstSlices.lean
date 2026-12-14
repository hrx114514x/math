import Suite.RankV10ProductFreeRankOne

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1700000

/-- A literal product-free Gram range excludes every rank-zero or rank-one
first slice at a nonzero first direction under full first support.
Unlike the extreme-cone version, this argument does not assume extremality. -/
theorem product_free_range_excludes_nonzero_rank_one_first_slices
    {A B F F' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (aBasis : Basis I ℂ A) (bBasis : Basis J ℂ B)
    (M : Matrix (I × J) (I × J) ℂ)
    (hM : M = actualGramMatrix (fun p : I × J => C (aBasis p.1) (bBasis p.2)))
    (productFree : ∀ (a : I → ℂ) (b : J → ℂ),
      (fun p : I × J => a p.1*b p.2) ≠ 0 →
        (fun p : I × J => a p.1*b p.2) ∉ LinearMap.range M.mulVecLin)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (a₀ : A) (ha₀arg : a₀ ≠ 0) : 2 ≤ Module.finrank ℂ (LinearMap.range (C a₀)) := by
  classical
  have hnz : ∃ b, C a₀ b ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact ha₀arg (fullA a₀ h)
  let T := C a₀
  obtain ⟨b₀,hb₀⟩ := hnz
  let e := T b₀
  have he : e ≠ 0 := hb₀
  have hne : LinearMap.range T ≠ ⊥ := by
    intro h
    have he' : e ∈ LinearMap.range T := ⟨b₀,rfl⟩
    exact he (by simpa only [h,Submodule.mem_bot] using he')
  have hpos : 0 < Module.finrank ℂ (LinearMap.range T) :=
    Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
  apply Classical.byContradiction
  intro h
  have hrank : Module.finrank ℂ (LinearMap.range T) = 1 := by
    change ¬ 2 ≤ Module.finrank ℂ (LinearMap.range T) at h
    omega
  let v₀ : LinearMap.range T := ⟨e,⟨b₀,rfl⟩⟩
  have hv₀ : v₀ ≠ 0 := fun hz => he (congrArg Subtype.val hz)
  have hv (b : B) : ∃ c : ℂ, c • e = T b := by
    have hh := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hrank
      (⟨T b,⟨b,rfl⟩⟩ : LinearMap.range T)
    obtain ⟨c,hc⟩ := hh
    exact ⟨c,congrArg Subtype.val hc⟩
  let lam : B →ₗ[ℂ] ℂ := (⟪e,e⟫_ℂ)⁻¹ • ((innerSL ℂ e).toLinearMap.comp T)
  have hnorm : ⟪e,e⟫_ℂ ≠ 0 := fun hz => he ((@inner_self_eq_zero ℂ _ _ _ _).mp hz)
  have hlam₀ : lam b₀ = 1 := by
    change (⟪e,e⟫_ℂ)⁻¹ * ⟪e,e⟫_ℂ = 1
    exact inv_mul_cancel₀ hnorm
  have hrow (b : B) : C a₀ b = lam b • C a₀ b₀ := by
    obtain ⟨c,hc⟩ := hv b
    have hl : lam b = c := by
      change (⟪e,e⟫_ℂ)⁻¹ * ⟪e,T b⟫_ℂ = c
      rw [← hc,inner_smul_right,mul_comm c, ←mul_assoc,inv_mul_cancel₀ hnorm,one_mul]
    change T b = lam b • e
    rw [hl,hc]
  let s : ℝ := ‖e‖⁻¹
  let u := (s:ℂ) • e
  have hs : s * ‖e‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)
  have hu : ‖u‖ = 1 := by
    change ‖s • e‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),hs]
  have hunit : ⟪u,u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  let f : A →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C.flip b₀)
  have hf0 : f a₀ ≠ 0 := by
    change ⟪(s:ℂ) • e,e⟫_ℂ ≠ 0
    rw [inner_smul_left,starRingEnd_apply]
    exact mul_ne_zero (star_ne_zero.mpr (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr he))) hnorm
  have row (a : A) (b : B) : ⟪u,C a b⟫_ℂ = f a * lam b := by
    let v := b - lam b • b₀
    have hv0 : C a₀ v = 0 := by
      dsimp [v]
      rw [map_sub,map_smul,hrow,sub_self]
    have horth := (orthog_of_product_zero gram hv0 a b₀).1
    have horth' : ⟪u,C a v⟫_ℂ = 0 := by
      change ⟪(s:ℂ) • e,C a v⟫_ℂ = 0
      rw [inner_smul_left,show ⟪e,C a v⟫_ℂ = 0 from horth,mul_zero]
    change ⟪u,C a (b - lam b • b₀)⟫_ℂ = 0 at horth'
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,sub_eq_zero] at horth'
    exact horth'.trans (mul_comm _ _)
  obtain ⟨i,hi⟩ : ∃ i, f (aBasis i) ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    have hf : f = 0 := aBasis.ext fun i => not_ne_iff.mp (fun h => hh ⟨i,h⟩)
    simp [hf] at hf0
  obtain ⟨j,hj⟩ : ∃ j, lam (bBasis j) ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    have hf : lam = 0 := bBasis.ext fun j => not_ne_iff.mp (fun h => hh ⟨j,h⟩)
    simp [hf] at hlam₀
  have hp := abstract_product_row_forces_product_in_range
    (fun i j => C (aBasis i) (bBasis j)) M hM u hunit (fun i => f (aBasis i))
      (fun j => lam (bBasis j)) (fun i j => row (aBasis i) (bBasis j)) ⟨i,j,mul_ne_zero hi hj⟩
  exact productFree (fun i => star (f (aBasis i))) (fun j => star (lam (bBasis j))) hp.1 hp.2

#print axioms product_free_range_excludes_nonzero_rank_one_first_slices
end PPTRank
