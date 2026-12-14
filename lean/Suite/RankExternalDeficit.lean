import Suite.RankActualNormalBudget
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators
namespace PPTRank

/-- Lower external-class count m≤t+g from the actual first support.
If the core functional subspace and the g external first functionals
take value zero, all the old crossed Gram columns vanish; full first
support then forces the first coordinate to be zero. -/
theorem core_external_count_from_gram_columns
    {A B F ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F)
    (U : Submodule ℂ A) (W : Submodule ℂ (U →ₗ[ℂ] ℂ))
    (extRows : ι → U →ₗ[ℂ] ℂ)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (columns : ∀ u : U, (∀ w : W, w.1 u = 0) → (∀ i, extRows i u = 0) →
      ∀ b, C u.1 b = 0) :
    Module.finrank ℂ U ≤ Module.finrank ℂ W + Fintype.card ι := by
  let Bc := Module.finBasis ℂ W
  let T : U →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) × (ι → ℂ) :=
    (LinearMap.pi (fun j => (Bc j : U →ₗ[ℂ] ℂ))).prod (LinearMap.pi extRows)
  have hin : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    have ht : T u = 0 := LinearMap.mem_ker.mp hu
    have hcore (j : Fin (Module.finrank ℂ W)) : (Bc j : U →ₗ[ℂ] ℂ) u = 0 :=
      congrArg (fun p : (Fin (Module.finrank ℂ W) → ℂ) × (ι → ℂ) => p.1 j) ht
    have hext (i : ι) : extRows i u = 0 :=
      congrArg (fun p : (Fin (Module.finrank ℂ W) → ℂ) × (ι → ℂ) => p.2 i) ht
    let ev : W →ₗ[ℂ] ℂ := (Module.Dual.eval ℂ U u).comp W.subtype
    have he : ev = 0 := Bc.ext fun j => hcore j
    have hW (w : W) : w.1 u = 0 := congrArg (fun f : W →ₗ[ℂ] ℂ => f w) he
    exact Subtype.ext (fullA u.1 (columns u hW hext))
  have hn := LinearMap.finrank_le_finrank_of_injective hin
  simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hn

/-- A rank-deficit regime that is now excluded: if the actual projected
Gram difference admits a negative diagonal realization for all external
classes at the common shifted slice, then m+s≤d+t. In particular the
surplus-zero regime contradicts m>d. This does not assert simultaneous
nonnormal realization for every second-side decomposition. -/
theorem external_rank_deficit_of_negative_realization
    {A B F F' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullB : ∀ y, (∀ a, C a y = 0) → y = 0)
    (U : Submodule ℂ A) (W : Submodule ℂ (U →ₗ[ℂ] ℂ))
    (extRows : ι → U →ₗ[ℂ] ℂ)
    (columns : ∀ u : U, (∀ w : W, w.1 u = 0) → (∀ i, extRows i u = 0) →
      ∀ b, C u.1 b = 0)
    (Sp : Submodule ℂ F') (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (h : A) (shift : B →ₗ[ℂ] V),
      Function.Injective (C h) ∧
      ∀ (T : (ι → ℂ) →ₗ[ℂ] B) (δ : ι → ℝ), (∀ i, δ i < 0) →
        (∀ x, ‖S.orthogonalProjection (C h (T x - (shift (T x) : B)))‖^2 -
          ‖Sp.orthogonalProjection (Cp h (T x - (shift (T x) : B)))‖^2 =
          ∑ i, Complex.normSq (x i) * δ i) →
        Module.finrank ℂ U + surplus C U ≤ d + Module.finrank ℂ W := by
  have hn := core_external_count_from_gram_columns C U W extRows fullA columns
  obtain ⟨h,shift,hi,hbudget⟩ :=
    count_negative_external_coordinates (ι := ι) C Cp gram fullB U Sp d dimE
  refine ⟨h,shift,hi,?_⟩
  intro T δ hδ hdiag
  have hcard := hbudget T δ hδ hdiag
  omega

#print axioms core_external_count_from_gram_columns
#print axioms external_rank_deficit_of_negative_realization
end PPTRank
