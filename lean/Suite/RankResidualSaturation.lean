import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace PPTRank

/-- A residual correcting a negative form must be injective on any strictly
negative subspace. This is the negative-index budget in rank-bound.tex. -/
theorem negative_subspace_le_residual_dimension
    {K X R : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    (S : Submodule K X) (N : X →ₗ[K] R) (q : X → ℝ)
    (nonnegative : ∀ z, N z = 0 → 0 ≤ q z)
    (negative : ∀ z ∈ S, z ≠ 0 → q z < 0) :
    Module.finrank K S ≤ Module.finrank K R := by
  let NS := N.comp S.subtype
  have hinj : Function.Injective NS := by
    apply (LinearMap.ker_eq_bot).mp
    rw [eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hn
    exact (not_lt_of_ge (nonnegative z.1 hz)) (negative z.1 z.2 hn)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- If the negative subspace already has the entire target dimension, every
inner vector with zero projected difference has zero (shifted) residual.
This is the cancellation argument of rank-bound.tex §4 and three-excess.tex. -/
theorem saturated_residual_vanishes
    {K X R : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    (S I : Submodule K X) [FiniteDimensional K S]
    (N : X →ₗ[K] R) (q : X → ℝ)
    (nonnegative : ∀ z, N z = 0 → 0 ≤ q z)
    (negative : ∀ z ∈ S, z ≠ 0 → q z < 0)
    (orthogonal : ∀ s ∈ S, ∀ z ∈ I, q (s+z) = q s + q z)
    (zero_inner : ∀ z ∈ I, q z = 0)
    (saturated : Module.finrank K S = Module.finrank K R) :
    I ≤ LinearMap.ker N := by
  let NS := N.comp S.subtype
  have hinj : Function.Injective NS := by
    apply (LinearMap.ker_eq_bot).mp
    rw [eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hn
    exact (not_lt_of_ge (nonnegative z.1 hz)) (negative z.1 z.2 hn)
  have hsurj : Function.Surjective NS :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank saturated).mp hinj
  intro z hz
  rw [LinearMap.mem_ker]
  by_contra hn
  obtain ⟨s, hs⟩ := hsurj (-N z)
  change N s.1 = -N z at hs
  have hs' : s.1 ≠ 0 := by
    intro he
    rw [he, map_zero] at hs
    exact hn (neg_eq_zero.mp hs.symm)
  have ht : N (s.1+z) = 0 := by
    rw [map_add, hs, neg_add_cancel]
  have hp := nonnegative _ ht
  rw [orthogonal _ s.2 _ hz, zero_inner _ hz, add_zero] at hp
  exact (not_lt_of_ge hp) (negative _ s.2 hs')

#print axioms negative_subspace_le_residual_dimension
#print axioms saturated_residual_vanishes
end PPTRank
