import Suite.RankV10CommonEigen
import Suite.RankV10SplitRow

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1600000

/-- Entrywise action of the adjoint in the external Gram coordinates. -/
theorem external_matrix_adjoint_action_inner {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (v w : EuclideanSpace ℂ n) :
    ⟪v, Matrix.toEuclideanLin M w⟫_ℂ = ⟪Matrix.toEuclideanLin Mᴴ v, w⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.piLp_equiv_toEuclideanLin_apply, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Under the whole-input block coordinate identities, an identically
normal external block really gives nonzero matched product Gram rows.
This uses only a common eigenvector, not a whole simultaneous eigenbasis.
The first coordinate is written as its old/added direct sum. -/
theorem matched_row_of_identically_normal_external_block
    {U H B F F' n : Type*} [AddCommGroup H] [Module ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    [Fintype n] [Nonempty n] [DecidableEq n]
    (C : (U × H) → B → F) (Cp : (U × H) → B → F')
    (gram : CrossGram C Cp) (lam₀ : U → ℂ) (oldNonzero : ∃ u, lam₀ u ≠ 0)
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] F)
    (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] F')
    (π : B → EuclideanSpace ℂ n) (onto : Function.Surjective π)
    (M : H →ₗ[ℂ] Matrix n n ℂ)
    (hn : ∀ h, (M h)ᴴ * M h = M h * (M h)ᴴ)
    (row : ∀ u h b v, ⟪J v, C (u,h) b⟫_ℂ =
      lam₀ u * ⟪v,π b⟫_ℂ + ⟪v, Matrix.toEuclideanLin (M h) (π b)⟫_ℂ)
    (rowp : ∀ u h b v, ⟪Jp v, Cp (u,h) b⟫_ℂ =
      star (lam₀ u) * ⟪v,π b⟫_ℂ + ⟪v, Matrix.toEuclideanLin (M h)ᴴ (π b)⟫_ℂ) :
    ∃ (v : F) (vp : F') (a : U × H → ℂ) (b : B → ℂ),
      (∃ i j, a i * b j ≠ 0) ∧
      (∀ i j, ⟪v, C i j⟫_ℂ = a i * b j) ∧
      (∀ i j, ⟪vp, Cp i j⟫_ℂ = star (a i) * b j) ∧
      CrossGram (fun i j => C i j - (a i * b j) • v)
        (fun i j => Cp i j - (star (a i) * b j) • vp) := by
  classical
  obtain ⟨w,hw,eig⟩ := common_eigenvector_of_normal_linear_family M hn
  choose μ hμ hμp using eig
  have hNorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let v := (↑‖w‖⁻¹ : ℂ) • w
  have hvnorm : ‖v‖ = 1 := by
    rw [show v = (‖w‖⁻¹ : ℝ) • w by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hNorm]
  have hv0 : v ≠ 0 := by intro h; simp [h] at hvnorm
  have hUnit : ⟪J v,J v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, J.norm_map, hvnorm]
    norm_num
  have hUnitp : ⟪Jp v,Jp v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Jp.norm_map, hvnorm]
    norm_num
  have hj (h : H) : Matrix.toEuclideanLin (M h) v = μ h • v := by
    simp only [v, map_smul, hμ, smul_smul, mul_comm]
  have hjp (h : H) : Matrix.toEuclideanLin (M h)ᴴ v = star (μ h) • v := by
    simp only [v, map_smul, hμp, smul_smul, mul_comm]
  let a : U × H → ℂ := fun p => lam₀ p.1 + μ p.2
  let b (x : B) := ⟪v,π x⟫_ℂ
  have hμ0 : μ 0 = 0 := by
    have h := hj 0
    rw [map_zero, map_zero, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hv0
  obtain ⟨u₀,hu₀⟩ := oldNonzero
  obtain ⟨x₀,hx₀⟩ := onto v
  have hb0 : b x₀ ≠ 0 := by
    dsimp only [b]
    rw [hx₀]
    exact fun hz => hv0 (inner_self_eq_zero.mp hz)
  have ha0 : a (u₀,0) ≠ 0 := by simpa [a,hμ0] using hu₀
  have ro (i : U × H) (j : B) : ⟪J v,C i j⟫_ℂ = a i * b j := by
    rcases i with ⟨u,h⟩
    rw [row, external_matrix_adjoint_action_inner, hjp, inner_smul_left v (π j) (star (μ h))]
    change lam₀ u * ⟪v,π j⟫_ℂ + star (star (μ h)) * ⟪v,π j⟫_ℂ =
      (lam₀ u + μ h) * ⟪v,π j⟫_ℂ
    rw [star_star, add_mul]
  have rp (i : U × H) (j : B) : ⟪Jp v,Cp i j⟫_ℂ = star (a i) * b j := by
    rcases i with ⟨u,h⟩
    rw [rowp, external_matrix_adjoint_action_inner, Matrix.conjTranspose_conjTranspose,
      hj, inner_smul_left v (π j) (μ h)]
    change star (lam₀ u) * ⟪v,π j⟫_ℂ + star (μ h) * ⟪v,π j⟫_ℂ =
      star (lam₀ u + μ h) * ⟪v,π j⟫_ℂ
    rw [star_add, add_mul]
  exact ⟨J v, Jp v, a,b, ⟨(u₀,0),x₀,mul_ne_zero ha0 hb0⟩,ro,rp,
    matched_product_row_split gram _ _ hUnit hUnitp a b ro rp⟩

#print axioms external_matrix_adjoint_action_inner
#print axioms matched_row_of_identically_normal_external_block
end PPTRank
