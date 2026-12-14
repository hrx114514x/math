import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Aggregation of all weighted traces in the target-residue event, using
the number of actual word fibers and their uniform fixed-word mass. -/
theorem target_fiber_mass {α β : Type*} [DecidableEq β]
    (X : Finset α) (f : α → β) (w : α → ℝ)
    (M P D : ℕ) (hP : 0 < P) (hM : 0 < M)
    (hcount : (X.image f).card ≤ M / P + 1)
    (hrow : ∀ z ∈ X.image f, (∑ x ∈ X.filter (fun x => f x = z), w x) ≤ (D : ℝ) / M) :
    (∑ x ∈ X, w x) ≤ ((M : ℝ) / P + 1) * (D : ℝ) / M := by
  classical
  have hPc : (0 : ℝ) < P := by exact_mod_cast hP
  have hMc : (0 : ℝ) < M := by exact_mod_cast hM
  have hcast : (((M / P : ℕ)) : ℝ) ≤ (M : ℝ) / P := by
    apply (le_div_iff₀ hPc).2
    exact_mod_cast Nat.div_mul_le_self M P
  have hreal : ((X.image f).card : ℝ) ≤ (M : ℝ) / P + 1 := by
    have hnat : ((X.image f).card : ℝ) ≤ ((M / P : ℕ) : ℝ) + 1 := by exact_mod_cast hcount
    linarith
  calc
    ∑ x ∈ X, w x = ∑ z ∈ X.image f, ∑ x ∈ X.filter (fun x => f x = z), w x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx) _
    _ ≤ ∑ _z ∈ X.image f, (D : ℝ) / M := Finset.sum_le_sum hrow
    _ = ((X.image f).card : ℝ) * ((D : ℝ) / M) := by simp
    _ ≤ ((M : ℝ) / P + 1) * ((D : ℝ) / M) :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = _ := (mul_div_assoc _ _ _).symm

#print axioms target_fiber_mass
end QuantitativePratt
