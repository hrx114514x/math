import Suite.RankV10AbstractGramCone
import Suite.RankV10NormalRow

open scoped Matrix ComplexOrder BigOperators InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2000000

/-- An extremality exclusion directly in the actual rank-sized Gram targets.
The projected row formulas are evaluations on the ENTIRE product basis,
the old first functional has a nonzero old basis evaluation, and the
external second-coordinate images span. Under those explicit
input-coordinate hypotheses, the block must be nonnormal somewhere. -/
theorem nonnormal_witness_in_actual_gram_spaces
    {U H A B n F F' : Type*} [AddCommGroup H] [Module ℂ H] [Fintype A] [Fintype B]
    [Fintype n] [Nonempty n] [DecidableEq n]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A → B → F) (Cp : A → B → F') (gram : CrossGram C Cp)
    (M : Matrix (A × B) (A × B) ℂ)
    (hM : M = actualGramMatrix (fun i : A × B => C i.1 i.2))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (nonproduct : ∀ (a : A → ℂ) (b : B → ℂ) (c : ℂ), M ≠ c • productRowGram a b)
    (old : A → U) (new : A → H) (lam₀ : U → ℂ)
    (oldNonzero : ∃ i, new i = 0 ∧ lam₀ (old i) ≠ 0)
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] F)
    (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] F')
    (π : B → EuclideanSpace ℂ n) (spanπ : Submodule.span ℂ (Set.range π) = ⊤)
    (D : H →ₗ[ℂ] Matrix n n ℂ)
    (row : ∀ i j v, ⟪J v, C i j⟫_ℂ =
      lam₀ (old i) * ⟪v,π j⟫_ℂ + ⟪v, Matrix.toEuclideanLin (D (new i)) (π j)⟫_ℂ)
    (rowp : ∀ i j v, ⟪Jp v, Cp i j⟫_ℂ =
      star (lam₀ (old i)) * ⟪v,π j⟫_ℂ +
        ⟪v, Matrix.toEuclideanLin (D (new i))ᴴ (π j)⟫_ℂ) :
    ∃ h, (D h)ᴴ * D h ≠ D h * (D h)ᴴ := by
  classical
  apply Classical.byContradiction
  intro hall
  have hn (h : H) : (D h)ᴴ * D h = D h * (D h)ᴴ :=
    not_ne_iff.mp (fun hne => hall ⟨h,hne⟩)
  obtain ⟨w,hw,eig⟩ := common_eigenvector_of_normal_linear_family D hn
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
  have hj (h : H) : Matrix.toEuclideanLin (D h) v = μ h • v := by
    simp only [v, map_smul, hμ, smul_smul, mul_comm]
  have hjp (h : H) : Matrix.toEuclideanLin (D h)ᴴ v = star (μ h) • v := by
    simp only [v, map_smul, hμp, smul_smul, mul_comm]
  have hμ0 : μ 0 = 0 := by
    have h := hj 0
    rw [map_zero, map_zero, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hv0
  let a (i : A) := lam₀ (old i) + μ (new i)
  let b (j : B) := ⟪v,π j⟫_ℂ
  obtain ⟨i,hi,hin⟩ := oldNonzero
  have hai : a i ≠ 0 := by simpa [a,hi,hμ0] using hin
  obtain ⟨j,hj0⟩ : ∃ j, b j ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have hh (z : EuclideanSpace ℂ n) (hz : z ∈ Submodule.span ℂ (Set.range π)) :
        ⟪v,z⟫_ℂ = 0 := by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨j,rfl⟩ := hz; exact not_ne_iff.mp (fun hj => h ⟨j,hj⟩)
      | zero => simp
      | add x y hx hy hzx hzy => simp [inner_add_right,hzx,hzy]
      | smul c x hx hzx => simp [inner_smul_right,hzx]
    exact hv0 (inner_self_eq_zero.mp (hh v (spanπ ▸ Submodule.mem_top)))
  have ro (i : A) (j : B) : ⟪J v,C i j⟫_ℂ = a i * b j := by
    rw [row, external_matrix_adjoint_action_inner, hjp,
      inner_smul_left v (π j) (star (μ (new i)))]
    change lam₀ (old i) * ⟪v,π j⟫_ℂ + star (star (μ (new i))) * ⟪v,π j⟫_ℂ =
      (lam₀ (old i) + μ (new i)) * ⟪v,π j⟫_ℂ
    rw [star_star, add_mul]
  have rp (i : A) (j : B) : ⟪Jp v,Cp i j⟫_ℂ = star (a i) * b j := by
    rw [rowp, external_matrix_adjoint_action_inner, Matrix.conjTranspose_conjTranspose,
      hj, inner_smul_left v (π j) (μ (new i))]
    change star (lam₀ (old i)) * ⟪v,π j⟫_ℂ + star (μ (new i)) * ⟪v,π j⟫_ℂ =
      star (lam₀ (old i) + μ (new i)) * ⟪v,π j⟫_ℂ
    rw [star_add, add_mul]
  exact extreme_nonproduct_excludes_abstract_matched_rows C Cp gram M hM extreme nonproduct _ _
    a b ro rp ⟨i,j,mul_ne_zero hai hj0⟩ (matched_product_row_split gram _ _ hUnit hUnitp a b ro rp)

#print axioms nonnormal_witness_in_actual_gram_spaces
end PPTRank
