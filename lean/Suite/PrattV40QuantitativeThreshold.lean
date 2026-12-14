import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- Real finite Chebyshev counting, exactly what converts the manuscript's
single-test and double-test Parseval energies into exceptional residues. -/
theorem marked_residue_threshold {α : Type*} (X : Finset α) (f : α → ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    (((X.filter (fun x => t < |f x|)).card : ℕ) : ℝ) * t^2 ≤
      ∑ x ∈ X, (f x)^2 := by
  classical
  let A := X.filter (fun x => t < |f x|)
  calc
    (A.card : ℝ) * t^2 = ∑ _x ∈ A, t^2 := by simp
    _ ≤ ∑ x ∈ A, (f x)^2 := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [sq_abs] using pow_le_pow_left₀ ht (Finset.mem_filter.mp hx).2.le 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- A marked-pair union over observation times costs at most the sum
of the separate finite Parseval-threshold budgets. -/
theorem marked_time_union_bound {α β : Type*} [DecidableEq α]
    (T : Finset β) (X : Finset α) (f : β → α → ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    (((T.biUnion (fun j => X.filter (fun x => t < |f j x|))).card : ℕ) : ℝ) * t^2 ≤
      ∑ j ∈ T, ∑ x ∈ X, (f j x)^2 := by
  classical
  let Fs := fun j => X.filter (fun x => t < |f j x|)
  have hc : (T.biUnion Fs).card ≤ ∑ j ∈ T, (Fs j).card := Finset.card_biUnion_le
  calc
    _ ≤ ((∑ j ∈ T, (Fs j).card : ℕ) : ℝ) * t^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = ∑ j ∈ T, ((Fs j).card : ℝ) * t^2 := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => marked_residue_threshold X (f j) t ht)

#print axioms marked_residue_threshold
#print axioms marked_time_union_bound
end QuantitativePratt
