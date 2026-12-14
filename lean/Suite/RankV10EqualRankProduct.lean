import Suite.RankV10EqualRankNormal
import Suite.RankV10ProductFreeRankOne
import Suite.RankMaximalSlice

open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
set_option maxHeartbeats 2600000

/-- If the actual unprimed Gram rank equals the full second support
and the second space is nonzero, the original PPT matrix's real range
contains a nonzero product direction. No low-rank separability
criterion is assumed: use an injective slice, derive the normal
family, and extract its common unit row. -/
theorem product_direction_at_rank_equal_to_second_support
    {A B F F' A₀ B₀ : Type*} [Fintype A₀] [Fintype B₀]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ y, (∀ a, C a y = 0) → y = 0)
    (d : Module.finrank ℂ F = Module.finrank ℂ B)
    (aBasis : Basis A₀ ℂ A) (bBasis : Basis B₀ ℂ B)
    (X : Matrix (A₀ × B₀) (A₀ × B₀) ℂ)
    (hX : X = actualGramMatrix (fun i : A₀ × B₀ => C (aBasis i.1) (bBasis i.2))) :
    ∃ (a : A₀ → ℂ) (b : B₀ → ℂ), (fun i : A₀ × B₀ => a i.1*b i.2) ≠ 0 ∧
      (fun i : A₀ × B₀ => a i.1*b i.2) ∈ LinearMap.range X.mulVecLin := by
  classical
  obtain ⟨h₀,hh⟩ := exists_injective_ppt_slice C (fun a b => Cp a b) g fullB
  let T : B ≃ₗ[ℂ] F := LinearEquiv.ofBijective (C h₀)
    ⟨hh,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d.symm).mp hh⟩
  let n := Fin (Module.finrank ℂ F)
  have hd : 0 < Module.finrank ℂ F := d.symm ▸ (Module.finrank_pos : 0 < Module.finrank ℂ B)
  letI : Nonempty n := ⟨⟨0,hd⟩⟩
  let J : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] F := (stdOrthonormalBasis ℂ F).repr.symm
  let E : EuclideanSpace ℂ n ≃ₗ[ℂ] B := J.toLinearEquiv.trans T.symm
  have old (x : EuclideanSpace ℂ n) : C h₀ (E x) = J x := T.apply_symm_apply _
  let Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] F' := {
    toLinearMap := (Cp h₀).comp E.toLinearMap
    norm_map' x := by
      have hh := g h₀ h₀ (E x) (E x)
      rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
      dsimp only at hh
      rw [old,J.norm_map] at hh
      have he : ‖Cp h₀ (E x)‖^2 = ‖x‖^2 := by exact_mod_cast hh
      change ‖Cp h₀ (E x)‖ = ‖x‖
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  }
  obtain ⟨M,hM,hproj⟩ :=
    equality_rank_normal_family_and_no_primed_residual C Cp g h₀ E J Jp old (fun _ => rfl)
  obtain ⟨w,hw,hm⟩ := common_eigenvector_of_normal_linear_family M hM
  choose μ hμ hμp using hm
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let v := (↑‖w‖⁻¹ : ℂ) • w
  have hvn : ‖v‖ = 1 := by
    change ‖(‖w‖⁻¹ : ℝ) • w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  have hUnit : ⟪J v,J v⟫_ℂ=1 := by rw [inner_self_eq_norm_sq_to_K,J.norm_map,hvn]; norm_num
  have hvp (h) : Matrix.toEuclideanLin (M h)ᴴ v = star (μ h) • v := by
    simp only [v,map_smul,hμp,smul_smul,mul_comm]
  let r : B →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp E.symm.toLinearMap
  let b₀ := E v
  have hr0 : r b₀ = 1 := by
    change ⟪v,E.symm (E v)⟫_ℂ=1
    rw [E.symm_apply_apply,inner_self_eq_norm_sq_to_K,hvn]
    norm_num
  have ro (h : A) (b : B) : ⟪J v,C h b⟫_ℂ = μ h * r b := by
    obtain ⟨y,rfl⟩ := E.surjective b
    rw [(hproj h y).1,J.inner_map_map,external_matrix_adjoint_action_inner,hvp,
      inner_smul_left,starRingEnd_apply,star_star]
    change μ h * ⟪v,y⟫_ℂ = μ h * ⟪v,E.symm (E y)⟫_ℂ
    rw [E.symm_apply_apply]
  let l : A →ₗ[ℂ] ℂ := {
    toFun := fun a => ⟪J v,C a b₀⟫_ℂ
    map_add' a c := by simp [map_add,inner_add_right]
    map_smul' t a := by simp [map_smul,inner_smul_right,smul_eq_mul]
  }
  have hl (h : A) : l h = μ h := by
    change ⟪J v,C h b₀⟫_ℂ = μ h
    rw [ro,hr0,mul_one]
  have hl0 : l h₀ = 1 := by
    change ⟪J v,C h₀ (E v)⟫_ℂ = 1
    rw [old,hUnit]
  obtain ⟨i,hi⟩ : ∃ i, l (aBasis i) ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    have h0 : l=0 := aBasis.ext fun i => not_ne_iff.mp fun he => hh ⟨i,he⟩
    simp [h0] at hl0
  obtain ⟨j,hj⟩ : ∃ j, r (bBasis j) ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    have h0 : r=0 := bBasis.ext fun j => not_ne_iff.mp fun he => hh ⟨j,he⟩
    simp [h0] at hr0
  refine ⟨fun i => star (l (aBasis i)),fun j => star (r (bBasis j)),?_⟩
  exact abstract_product_row_forces_product_in_range
    (fun i j => C (aBasis i) (bBasis j)) X hX (J v) hUnit
    (fun i => l (aBasis i)) (fun j => r (bBasis j))
    (fun i j => by
      change ⟪J v,C (aBasis i) (bBasis j)⟫_ℂ = l (aBasis i) * r (bBasis j)
      rw [hl,ro]) ⟨i,j,mul_ne_zero hi hj⟩

#print axioms product_direction_at_rank_equal_to_second_support
end PPTRank
