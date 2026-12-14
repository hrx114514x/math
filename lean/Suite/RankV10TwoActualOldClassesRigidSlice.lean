import Suite.RankV10ActualGramNeighborSymmetry
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4200000
/-- The two proportionality classes in the last-five source, when
both are actual mutually orthogonal Gram images, force its
`rigidslice` identity in the original (unshifted) second space. -/
theorem two_actual_orthogonal_old_classes_force_rigid_slice
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (l₁ l₂ : A→ₗ[ℂ] ℂ) (T₁ T₂ : B→ₗ[ℂ] E)
    (factor : ∀ a b,C a b=l₁ a • T₁ b+l₂ a • T₂ b)
    (orth : ∀ b d,⟪T₁ b,T₂ d⟫_ℂ=0)
    (u : A) (hu : ¬(l₁ u=0 ∧ l₂ u=0))
    (b₀ : B) (zero : C u b₀=0) (nz : T₁ b₀≠0 ∨ T₂ b₀≠0) :
    ∀ a, ∃ c : ℂ, ∀ b,(LinearMap.range (C u)).orthogonalProjectionFn (C a b)=c • C u b := by
  have hs₁ : l₁ u • T₁ b₀=0 := by
    have Z := factor u b₀
    rw [zero] at Z
    have H := congrArg (fun v : E=>⟪T₁ b₀,v⟫_ℂ) Z
    change ⟪T₁ b₀,0⟫_ℂ=⟪T₁ b₀,l₁ u • T₁ b₀+l₂ u • T₂ b₀⟫_ℂ at H
    rw [inner_zero_right,inner_add_right,inner_smul_right,inner_smul_right,orth,mul_zero,add_zero] at H
    rcases mul_eq_zero.mp H.symm with h|h
    · rw [h,zero_smul]
    · rw [(inner_self_eq_zero.mp h),smul_zero]
  have hs₂ : l₂ u • T₂ b₀=0 := by
    have H := factor u b₀
    rw [zero,hs₁,zero_add] at H
    exact H.symm
  have live : l₁ u=0 ∨ l₂ u=0 := by
    rcases nz with h|h
    · exact Or.inl ((smul_eq_zero.mp hs₁).resolve_right h)
    · exact Or.inr ((smul_eq_zero.mp hs₂).resolve_right h)
  intro a
  rcases live with h₁|h₂
  · have h₂ : l₂ u≠0 := fun H => hu ⟨h₁,H⟩
    let L := LinearMap.range (C u)
    have hCu (b : B) : C u b=l₂ u • T₂ b := by rw [factor,h₁,zero_smul,zero_add]
    have hT (b : B) : T₂ b∈L := by
      refine ⟨(l₂ u)⁻¹ • b,?_⟩
      rw [hCu,map_smul,smul_smul,mul_inv_cancel₀ h₂,one_smul]
    have hPerp (b : B) : T₁ b∈Lᗮ := by
      apply (Submodule.mem_orthogonal' _ _).mpr
      rintro _ ⟨d,rfl⟩
      rw [hCu,inner_smul_right,orth,mul_zero]
    have hp₁ (b : B) : L.orthogonalProjectionFn (T₁ b)=0 :=
      congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr (hPerp b))
    have hp₂ (b : B) : L.orthogonalProjectionFn (T₂ b)=T₂ b :=
      Submodule.orthogonalProjection_eq_self_iff.mpr (hT b)
    refine ⟨l₂ a/(l₂ u),fun b => ?_⟩
    let PL := L.subtype.comp L.orthogonalProjection.toLinearMap
    change PL (C a b)=_
    rw [factor,map_add,map_smul,map_smul,show PL (T₁ b)=_ from hp₁ b,show PL (T₂ b)=_ from hp₂ b,smul_zero,zero_add,hCu,smul_smul,div_mul_cancel₀ _ h₂]
  · have h₁ : l₁ u≠0 := fun H => hu ⟨H,h₂⟩
    let L := LinearMap.range (C u)
    have hCu (b : B) : C u b=l₁ u • T₁ b := by rw [factor,h₂,zero_smul,add_zero]
    have hT (b : B) : T₁ b∈L := by
      refine ⟨(l₁ u)⁻¹ • b,?_⟩
      rw [hCu,map_smul,smul_smul,mul_inv_cancel₀ h₁,one_smul]
    have hPerp (b : B) : T₂ b∈Lᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨d,rfl⟩
      rw [hCu,inner_smul_left,orth,mul_zero]
    have hp₂ (b : B) : L.orthogonalProjectionFn (T₂ b)=0 :=
      congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr (hPerp b))
    have hp₁ (b : B) : L.orthogonalProjectionFn (T₁ b)=T₁ b :=
      Submodule.orthogonalProjection_eq_self_iff.mpr (hT b)
    refine ⟨l₁ a/(l₁ u),fun b => ?_⟩
    let PL := L.subtype.comp L.orthogonalProjection.toLinearMap
    change PL (C a b)=_
    rw [factor,map_add,map_smul,map_smul,show PL (T₁ b)=_ from hp₁ b,show PL (T₂ b)=_ from hp₂ b,smul_zero,add_zero,hCu,smul_smul,div_mul_cancel₀ _ h₁]
#print axioms two_actual_orthogonal_old_classes_force_rigid_slice
end PPTRank
