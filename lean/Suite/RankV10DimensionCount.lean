import Suite.RankV10Assemble
import Suite.RankExternalDeficit

open scoped Matrix BigOperators InnerProductSpace
namespace PPTRank

/-- Combine the actual lower support count and upper negative-index
count. No choice of a common negative realization is supplied.  The
external normal-block exclusion is represented by a separate witness
per class, and the stated block projections are concrete hypotheses. -/
theorem rank_deficit_from_nonnormal_coordinate_blocks
    {A B F F' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (gram : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullB : ∀ y, (∀ a, C a y = 0) → y = 0)
    (U : Submodule ℂ A) (W : Submodule ℂ (U →ₗ[ℂ] ℂ))
    (extRows : ι → U →ₗ[ℂ] ℂ)
    (columns : ∀ u : U, (∀ w : W, w.1 u = 0) → (∀ i, extRows i u = 0) →
      ∀ b, C u.1 b = 0)
    (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d)
    (n : ι → Type*) [∀ i, Fintype (n i)]
    (emb : ∀ i, (n i → ℂ) →ₗ[ℂ] B)
    (M : ∀ i, A →ₗ[ℂ] Matrix (n i) (n i) ℂ)
    (hit : ∀ i, ∃ h, (M i h)ᴴ * M i h ≠ M i h * (M i h)ᴴ) :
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
  intro ortho square
  have hLower := core_external_count_from_gram_columns C U W extRows fullA columns
  have hUpper :=
    external_count_from_nonnormal_coordinate_blocks C Cp gram fullB U d dimE n emb M hit ortho square
  omega

#print axioms rank_deficit_from_nonnormal_coordinate_blocks
end PPTRank
