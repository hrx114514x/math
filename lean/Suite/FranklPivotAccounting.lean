import Mathlib.Tactic

namespace FranklPivotAccounting
open Finset

variable {A : Type*}

/-- Contribution of each nonpivot head to the lower bound on a row; one
term is active exactly when this zero-based row is below its pivot threshold. -/
noncomputable def rowScore (S : Finset A) (e : A → ℕ) (w : A → ℝ) (h : ℕ) : ℝ :=
  ∑ a ∈ S, if h < e a then w a else 0

theorem rowScore_antitone (S : Finset A) (e : A → ℕ) (w : A → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) : Antitone (rowScore S e w) := by
  intro i j hij
  unfold rowScore
  apply Finset.sum_le_sum
  intro a ha
  by_cases hja : j < e a
  · rw [if_pos hja, if_pos (hij.trans_lt hja)]
  · rw [if_neg hja]
    split_ifs
    · exact hw a ha
    · exact le_rfl

/-- The average row score is exactly the total nonpivot score with each
original pivot factor restored: every head of pivot threshold e occurs in
exactly e rows, regardless of the number of heads or cycles of dependence. -/
theorem average_rowScore (S : Finset A) (e : A → ℕ) (w : A → ℝ) (m : ℕ)
    (he : ∀ a ∈ S, e a ≤ m) :
    (∑ h ∈ range m, rowScore S e w h) /(m:ℝ) =
      ∑ a ∈ S, ((e a:ℝ)/(m:ℝ))*w a := by
  simp only [rowScore]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have hfilter : (range m).filter (fun h => h < e a) = range (e a) := by
    ext h
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hh => ⟨hh.trans_le (he a ha),hh⟩⟩
  rw [← Finset.sum_filter, hfilter]
  simp [nsmul_eq_mul, mul_div_assoc, mul_comm, mul_left_comm]

end FranklPivotAccounting

#print axioms FranklPivotAccounting.rowScore_antitone
#print axioms FranklPivotAccounting.average_rowScore
