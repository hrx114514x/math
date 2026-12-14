import Suite.RankV10ProductFreeRankOne

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1700000

/-- A literal product-free Gram range excludes every rank-zero or rank-one
opposite slice at a nonzero second direction under full second support.
Unlike the extreme-cone version, this argument does not assume extremality. -/
theorem product_free_range_excludes_nonzero_rank_one_second_slices
    {A B F F' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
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
    (fullB : ∀ b, (∀ a, C a b = 0) → b = 0)
    (b₀ : B) (hb₀ : b₀ ≠ 0) : 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b₀)) := by
  classical
  have hnz : ∃ a, C a b₀ ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hb₀ (fullB b₀ h)
  let T := C.flip b₀
  obtain ⟨a₀,ha₀⟩ := hnz
  let e := T a₀
  have he : e ≠ 0 := ha₀
  have hne : LinearMap.range T ≠ ⊥ := by
    intro h
    have he' : e ∈ LinearMap.range T := ⟨a₀,rfl⟩
    exact he (by simpa only [h,Submodule.mem_bot] using he')
  have hpos : 0 < Module.finrank ℂ (LinearMap.range T) :=
    Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
  apply Classical.byContradiction
  intro h
  have hrank : Module.finrank ℂ (LinearMap.range T) = 1 := by
    change ¬ 2 ≤ Module.finrank ℂ (LinearMap.range T) at h
    omega
  let v₀ : LinearMap.range T := ⟨e,⟨a₀,rfl⟩⟩
  have hv₀ : v₀ ≠ 0 := fun hz => he (congrArg Subtype.val hz)
  have hv (a : A) : ∃ c : ℂ, c • e = T a := by
    have hh := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hrank
      (⟨T a,⟨a,rfl⟩⟩ : LinearMap.range T)
    obtain ⟨c,hc⟩ := hh
    exact ⟨c,congrArg Subtype.val hc⟩
  let lam : A →ₗ[ℂ] ℂ := (⟪e,e⟫_ℂ)⁻¹ • ((innerSL ℂ e).toLinearMap.comp T)
  have hnorm : ⟪e,e⟫_ℂ ≠ 0 := fun hz => he ((@inner_self_eq_zero ℂ _ _ _ _).mp hz)
  have hlam₀ : lam a₀ = 1 := by
    change (⟪e,e⟫_ℂ)⁻¹ * ⟪e,e⟫_ℂ = 1
    exact inv_mul_cancel₀ hnorm
  have hrow (a : A) : C a b₀ = lam a • C a₀ b₀ := by
    obtain ⟨c,hc⟩ := hv a
    have hl : lam a = c := by
      change (⟪e,e⟫_ℂ)⁻¹ * ⟪e,T a⟫_ℂ = c
      rw [← hc,inner_smul_right,mul_comm c, ←mul_assoc,inv_mul_cancel₀ hnorm,one_mul]
    change T a = lam a • e
    rw [hl,hc]
  obtain ⟨a,b,hx,hxR⟩ := second_rank_one_slice_forces_product_in_range C Cp gram aBasis bBasis M hM
    a₀ b₀ lam hlam₀ ha₀ hrow
  exact productFree a b hx hxR

#print axioms product_free_range_excludes_nonzero_rank_one_second_slices
end PPTRank
