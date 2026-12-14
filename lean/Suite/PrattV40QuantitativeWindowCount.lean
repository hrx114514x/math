import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace QuantitativePratt
open scoped BigOperators

/-- A counted collection of offending windows cannot exceed the global excess
divided by the local threshold, after accounting for overlap. -/
theorem expensive_window_count {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (F : Finset κ) (W : κ → Finset ι)
    (e : ι → ℝ) (E : ℝ) (l : ℕ)
    (he : ∀ i ∈ S, 0 ≤ e i)
    (hW : ∀ w ∈ F, W w ⊆ S)
    (hE : ∀ w ∈ F, E ≤ ∑ i ∈ W w, e i)
    (hl : ∀ i ∈ S, (F.filter (fun w => i ∈ W w)).card ≤ l) :
    (F.card : ℝ) * E ≤ l * ∑ i ∈ S, e i := by
  classical
  calc
    (F.card : ℝ) * E = ∑ _w ∈ F, E := by simp
    _ ≤ ∑ w ∈ F, ∑ i ∈ W w, e i := Finset.sum_le_sum hE
    _ = ∑ w ∈ F, ∑ i ∈ S, if i ∈ W w then e i else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun hi => ⟨hW w hw hi, hi⟩, And.right⟩
    _ = ∑ i ∈ S, ∑ w ∈ F, if i ∈ W w then e i else 0 := Finset.sum_comm
    _ ≤ ∑ i ∈ S, (l : ℝ) * e i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl i hi)) (he i hi)
    _ = _ := (Finset.mul_sum _ _ _).symm

#print axioms expensive_window_count
end QuantitativePratt
