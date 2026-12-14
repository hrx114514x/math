import Suite.RankV10AffineJetCRTDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nullstellensatz

namespace PPTRank
open scoped BigOperators
open MvPolynomial
set_option maxHeartbeats 1800000

/-- The literal cotangent jet bounds hold simultaneously at all old
zeros. A single extra zero of any positive order consumes at least
one further unit of the same global length budget. -/
theorem affine_jet_budget
    {J : Type*} [Fintype J] (x : J → Fin 2 → ℂ) (hx : Function.Injective x)
    (k : J → ℕ) (hk : ∀ j, 0 < k j)
    (I : Ideal (MvPolynomial (Fin 2) ℂ))
    [FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ I)]
    (hI : ∀ j, I ≤ (affineJetPointIdeal (x j))^(k j)) :
    (∑ j, (k j+1).choose 2) ≤ Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) := by
  let R := MvPolynomial (Fin 2) ℂ
  let K : Ideal R := ⨅ j, (affineJetPointIdeal (x j))^(k j)
  let f : (R ⧸ I) →ₐ[ℂ] (R ⧸ K) := Ideal.quotientMapₐ K (AlgHom.id ℂ R) (le_iInf hI)
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨Ideal.Quotient.mk I r,rfl⟩
  rw [← affine_jet_crt_finrank x hx k hk]
  have hdim := f.toLinearMap.finrank_range_add_finrank_ker
  have hr : LinearMap.range f.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr (show Function.Surjective f.toLinearMap from hf)
  rw [hr,(Submodule.topEquiv : (⊤ : Submodule ℂ (R ⧸ K)) ≃ₗ[ℂ] (R ⧸ K)).finrank_eq] at hdim
  change Module.finrank ℂ (R ⧸ K) ≤ Module.finrank ℂ (R ⧸ I)
  omega

/-- If an affine ideal has a list of old zeros saturating its complete
jet budget, it cannot have an additional distinct zero. -/
theorem saturated_jet_budget_excludes_other_affine_zero
    {J : Type*} [Fintype J] (x : J → Fin 2 → ℂ) (hx : Function.Injective x)
    (k : J → ℕ) (hk : ∀ j, 0 < k j)
    (I : Ideal (MvPolynomial (Fin 2) ℂ))
    [FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ I)]
    (hI : ∀ j, I ≤ (affineJetPointIdeal (x j))^(k j))
    (hS : Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = (∑ j, (k j+1).choose 2)) :
    zeroLocus I ⊆ Set.range x := by
  classical
  intro y hy
  by_contra hn
  let X : Option J → Fin 2 → ℂ := Option.elim' y x
  let K : Option J → ℕ := Option.elim' 1 k
  have hX : Function.Injective X := by
    rintro (i|i) (j|j) h
    · rfl
    · exact False.elim (hn ⟨j,h.symm⟩)
    · exact False.elim (hn ⟨i,h⟩)
    · exact congrArg some (hx h)
  have hK (i : Option J) : 0 < K i := by
    cases i with
    | none => exact Nat.zero_lt_one
    | some i => exact hk i
  have hI' (i : Option J) : I ≤ (affineJetPointIdeal (X i))^(K i) := by
    cases i with
    | none =>
      change I ≤ (affineJetPointIdeal y)^1
      simpa only [pow_one] using hy
    | some i => exact hI i
  have he := affine_jet_budget X hX K hK I hI'
  rw [Fintype.sum_option,hS] at he
  change 1 + (∑ j, (k j+1).choose 2) ≤ _ at he
  omega

#print axioms affine_jet_budget
#print axioms saturated_jet_budget_excludes_other_affine_zero
end PPTRank
