import Suite.RankV10NormalEigenbasis
import Suite.RankV10EqualRankProduct

open scoped Matrix InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 2600000

/-- A normal family in normalized equality-rank coordinates supplies
all product rows, hence a literal expansion with at most the second
support dimension, not just a single product direction. -/
theorem normalized_equal_rank_has_product_expansion
    {A B F F' A₀ B₀ n : Type*} [Fintype A₀] [Fintype B₀]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    [Fintype n] [DecidableEq n]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (h₀ : A) (E : EuclideanSpace ℂ n ≃ₗ[ℂ] B) (J : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] F)
    (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] F')
    (old : ∀ v, C h₀ (E v) = J v) (oldp : ∀ v, Cp h₀ (E v) = Jp v)
    (aBasis : Basis A₀ ℂ A) (bBasis : Basis B₀ ℂ B) :
    ∃ (a : Fin (Fintype.card n) → A₀ → ℂ) (b : Fin (Fintype.card n) → B₀ → ℂ),
      actualGramMatrix (fun i : A₀ × B₀ => C (aBasis i.1) (bBasis i.2)) =
        ∑ j, productRowGram (a j) (b j) := by
  classical
  obtain ⟨M,hm,hp⟩ := equality_rank_normal_family_and_no_primed_residual C Cp g h₀ E J Jp old oldp
  obtain ⟨v,hv⟩ := orthonormal_eigenbasis_for_normal_linear_family M hm
  choose μ hμ using hv
  let w := v.map J
  let a (i : Fin (Fintype.card n)) (x : A₀) := star (μ (aBasis x) i)
  let b (i : Fin (Fintype.card n)) (y : B₀) := ⟪v i,E.symm (bBasis y)⟫_ℂ
  have hrow (i : Fin (Fintype.card n)) (x : A₀) (y : B₀) :
      ⟪w i,C (aBasis x) (bBasis y)⟫_ℂ = a i x*b i y := by
    rw [← E.apply_symm_apply (bBasis y), (hp (aBasis x) _).1]
    change ⟪J (v i),J (Matrix.toEuclideanLin (M (aBasis x)) (E.symm (bBasis y)))⟫_ℂ = _
    rw [J.inner_map_map,external_matrix_adjoint_action_inner,hμ,inner_smul_left]
    change star (μ (aBasis x) i) * ⟪v i,E.symm (bBasis y)⟫_ℂ = a i x*b i y
    rfl
  refine ⟨a,b,?_⟩
  apply Matrix.ext
  intro i j
  change ⟪C (aBasis i.1) (bBasis i.2),C (aBasis j.1) (bBasis j.2)⟫_ℂ =
    (∑ k, productRowGram (a k) (b k)) i j
  rw [← w.sum_inner_mul_inner,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← inner_conj_symm (C (aBasis i.1) (bBasis i.2)) (w k), hrow, hrow]
  all_goals rfl

/-- Actual equality of global rank and full second support gives a
short pure-product expansion, with the number of terms equal to the
second support dimension. Slice normalization and simultaneous
orthonormal diagonalization are constructed, not assumed. -/
theorem equal_second_support_rank_has_pure_product_expansion
    {A B F F' A₀ B₀ : Type*} [Fintype A₀] [Fintype B₀]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ y, (∀ a, C a y = 0) → y = 0)
    (d : Module.finrank ℂ F = Module.finrank ℂ B)
    (aBasis : Basis A₀ ℂ A) (bBasis : Basis B₀ ℂ B) :
    ∃ (a : Fin (Module.finrank ℂ B) → A₀ → ℂ) (b : Fin (Module.finrank ℂ B) → B₀ → ℂ),
      actualGramMatrix (fun i : A₀ × B₀ => C (aBasis i.1) (bBasis i.2)) =
        ∑ j, productRowGram (a j) (b j) := by
  classical
  obtain ⟨h₀,hh⟩ := exists_injective_ppt_slice C (fun a b => Cp a b) g fullB
  let T : B ≃ₗ[ℂ] F := LinearEquiv.ofBijective (C h₀)
    ⟨hh,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d.symm).mp hh⟩
  let n := Fin (Module.finrank ℂ F)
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
  obtain ⟨aa,bb,hExp⟩ :=
    normalized_equal_rank_has_product_expansion C Cp g h₀ E J Jp old (fun _ => rfl) aBasis bBasis
  have hcard : Fintype.card n = Module.finrank ℂ B := (Fintype.card_fin _).trans d
  let ee : Fin (Fintype.card n) ≃ Fin (Module.finrank ℂ B) := finCongr hcard
  refine ⟨fun i => aa (ee.symm i),fun i => bb (ee.symm i),hExp.trans ?_⟩
  exact (Equiv.sum_comp ee.symm (fun i => productRowGram (aa i) (bb i))).symm

#print axioms normalized_equal_rank_has_product_expansion
#print axioms equal_second_support_rank_has_pure_product_expansion
end PPTRank
