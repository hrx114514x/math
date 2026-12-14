import Suite.GlueV11Normalize

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section rational
variable {J : Type} [Fintype J]

theorem rational_preimage_of_complex (X : Matrix J J ℚ) (v : J → ℚ) (w : J → ℂ)
    (hw : (X.map (Rat.castHom ℂ)) *ᵥ w = fun i => (v i : ℂ)) :
    ∃ z : J → ℚ, X *ᵥ z = v := by
  classical
  let F : ℚ →ₗ[ℚ] ℂ := Algebra.linearMap ℚ ℂ
  have inj : Function.Injective F := (Algebra.ofId ℚ ℂ).injective
  have bot : LinearMap.ker F = ⊥ := LinearMap.ker_eq_bot.mpr inj
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective bot
  refine ⟨fun j => G (w j),?_⟩
  funext i
  have h : G (((X.map (Rat.castHom ℂ)) *ᵥ w) i) = v i := by
    rw [hw]
    exact LinearMap.congr_fun hG (v i)
  change G (∑ j, (X i j : ℂ) * w j) = v i at h
  rw [map_sum] at h
  change (∑ j, X i j * G (w j)) = v i
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  exact (G.map_smul (X i j) (w j)).symm

end rational

section rectangles
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "P₀" => commonProjector

theorem pivot_dot_product (v : I → ℂ) : pVec ⬝ᵥ v = v p := by
  rw [dotProduct]
  rw [Finset.sum_eq_single p]
  · simp
  · intro j _ hj
    simp [pVec_else j hj]
  · simp

/-- A rational input matrix containing the common coordinate product
admits a *rational* maximal-subtraction scaling. Complex solvability
suffices: rational solvability descends along a ℚ-linear retraction. -/
theorem rational_maximal_common_projector_scale (X : Matrix I I ℚ)
    (hPSD : (X.map (Rat.castHom ℂ)).PosSemidef)
    (hp : pVec ∈ ran (X.map (Rat.castHom ℂ))) :
    ∃ q : ℚ, 0 < q ∧
      let Y : M₀ := (q:ℂ) • X.map (Rat.castHom ℂ)
      (Y-P₀).PosSemidef ∧ pVec ∉ ran (Y-P₀) ∧
      (∀ t : ℝ, (Y-(t:ℂ) • P₀).PosSemidef ↔ t ≤ 1) := by
  classical
  let W := X.map (Rat.castHom ℂ)
  obtain ⟨d,dp,hD,hNo,H⟩ := maximal_common_projector_scale hPSD hp
  let vv : I → ℚ := Pi.single p 1
  have vve : pVec = fun k => (vv k : ℂ) := by
    ext k
    by_cases h : k=p
    · subst k; simp [vv]
    · simp [vv,Pi.single_apply,h,Ne.symm h]
  obtain ⟨w,hw⟩ := hp
  have hw' : W *ᵥ w = fun i => (vv i : ℂ) := hw.trans vve
  obtain ⟨z,hz⟩ := rational_preimage_of_complex X vv w hw'
  let u : I → ℂ := fun i => (z i : ℂ)
  have hu : W *ᵥ u = pVec := by
    funext i
    rw [vve]
    have hh := congrArg (Rat.castHom ℂ) (congrFun hz i)
    change (Rat.castHom ℂ) (∑ j, X i j * z j) = (vv i : ℂ) at hh
    rw [map_sum] at hh
    simpa only [map_mul,Rat.coe_castHom] using hh
  let q : ℚ := z p
  have he : (d:ℂ) = (q:ℂ) := by
    by_contra! h
    let D := (d:ℂ) • W-P₀
    have huD : D *ᵥ u = ((d:ℂ)-(q:ℂ)) • pVec := by
      dsimp only [D]
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,hu,← Matrix.mulVecLin_apply,
        cp_mulvec,pivot_dot_product,sub_smul]
    have hD' : pVec ∈ ran D := by
      refine ⟨((d:ℂ)-(q:ℂ))⁻¹ • u,?_⟩
      change D *ᵥ (((d:ℂ)-(q:ℂ))⁻¹ • u) = pVec
      rw [Matrix.mulVec_smul,huD,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr h),one_smul]
    exact hNo hD'
  have qq : (q:ℝ) = d := by exact_mod_cast he.symm
  refine ⟨q,by exact_mod_cast (qq.symm ▸ dp),?_⟩
  rw [← he]
  exact ⟨hD,hNo,H⟩

#print axioms rational_maximal_common_projector_scale
end rectangles
end LeanSuite.GlueV10
