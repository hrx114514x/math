import Suite.RankV10ExtremeNormalAbstract
import Suite.RankV10DimensionCount

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2200000

/-- Conditional structural form of the external-class rank bound from
rank-bound §3, with actual cone extremality supplying individual
nonnormal witnesses. Both the extreme-ray test and the residual
dimension use the SAME Gram family and rank-sized target spaces.
No generic h, diagonal negative realization, or identically-nonnormal
assumption is supplied. The original external block decomposition
and its coordinate identities are still explicit inputs. -/
theorem external_rank_deficit_of_extreme_coordinate_blocks
    {A₀ B₀ I A B H U₀ F F' : Type*} [Fintype A₀] [Fintype B₀] [Fintype I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup H] [Module ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (gram : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (aBasis : Basis A₀ ℂ A) (bBasis : Basis B₀ ℂ B)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullB : ∀ b, (∀ a, C a b = 0) → b = 0)
    (U : Submodule ℂ A) (W : Submodule ℂ (U →ₗ[ℂ] ℂ))
    (extRows : I → U →ₗ[ℂ] ℂ)
    (columns : ∀ u : U, (∀ w : W, w.1 u = 0) → (∀ i, extRows i u = 0) →
      ∀ b, C u.1 b = 0)
    (d : ℕ) (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d)
    (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, Nonempty (n i)] [∀ i, DecidableEq (n i)]
    (emb : ∀ i, (n i → ℂ) →ₗ[ℂ] B) (M : ∀ i, A →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (includeH : H →ₗ[ℂ] A) (old : A₀ → U₀) (new : A₀ → H)
    (lam₀ : I → U₀ → ℂ)
    (oldNonzero : ∀ i, ∃ x, new x = 0 ∧ lam₀ i (old x) ≠ 0)
    (J : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] F)
    (Jp : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] F')
    (π : ∀ i, B₀ → EuclideanSpace ℂ (n i))
    (spanπ : ∀ i, Submodule.span ℂ (Set.range (π i)) = ⊤) :
    let X := actualGramMatrix (fun p : A₀ × B₀ => C (aBasis p.1) (bBasis p.2))
    (∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X) →
    (∀ (a : A₀ → ℂ) (b : B₀ → ℂ) (c : ℂ), X ≠ c • productRowGram a b) →
    (∀ i x y v, ⟪J i v, C (aBasis x) (bBasis y)⟫_ℂ =
      lam₀ i (old x) * ⟪v,π i y⟫_ℂ +
        ⟪v, Matrix.toEuclideanLin (M i (includeH (new x))) (π i y)⟫_ℂ) →
    (∀ i x y v, ⟪Jp i v, Cp (aBasis x) (bBasis y)⟫_ℂ =
      star (lam₀ i (old x)) * ⟪v,π i y⟫_ℂ +
        ⟪v, Matrix.toEuclideanLin (M i (includeH (new x)))ᴴ (π i y)⟫_ℂ) →
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    let D (h : A) := S.orthogonalProjection.toLinearMap.comp (C h)
    let Dp (h : A) := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
    (∀ h i j, i ≠ j → ∀ u v, ⟪D h (emb i u), D h (emb j v)⟫_ℂ = 0 ∧
      ⟪Dp h (emb i u), Dp h (emb j v)⟫_ℂ = 0) →
    (∀ h i v, ‖D h (emb i v)‖^2 - ‖Dp h (emb i v)‖^2 =
      (star v ⬝ᵥ (((M i h)ᴴ * M i h - M i h * (M i h)ᴴ) *ᵥ v)).re) →
    Module.finrank ℂ U + surplus C U ≤ d + Module.finrank ℂ W := by
  dsimp only
  intro extreme nonproduct row rowp orth quad
  have hgram : CrossGram (fun a b => C (aBasis a) (bBasis b))
      (fun a b => Cp (aBasis a) (bBasis b)) :=
    fun x z y w => gram (aBasis x) (aBasis z) (bBasis y) (bBasis w)
  have hit (i : I) : ∃ h, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ := by
    obtain ⟨h,hh⟩ := nonnormal_witness_in_actual_gram_spaces
      (fun a b => C (aBasis a) (bBasis b)) (fun a b => Cp (aBasis a) (bBasis b))
      hgram _ rfl extreme nonproduct old new (lam₀ i) (oldNonzero i)
      (J i) (Jp i) (π i) (spanπ i) ((M i).comp includeH) (row i) (rowp i)
    exact ⟨includeH h,hh⟩
  exact rank_deficit_from_nonnormal_coordinate_blocks C Cp gram fullA fullB U W extRows columns
    d dimE n emb M hit orth quad

#print axioms external_rank_deficit_of_extreme_coordinate_blocks
end PPTRank
