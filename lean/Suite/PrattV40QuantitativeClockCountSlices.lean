import Suite.PrattV40QuantitativeSourceClockWindowsExact
import Suite.PrattV40QuantitativeBlockWords
import Suite.PrattV40QuantitativeClockWordSlice

namespace QuantitativePratt
open scoped BigOperators
open Classical

theorem list_filter_length_eq_range_getD {α : Type*} (d : α) (P : α → Prop) (L : List α) :
    (L.filter (fun z => decide (P z))).length =
      ∑ i ∈ Finset.range L.length, if P (L[i]?.getD d) then (1:ℕ) else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [← ih]
    by_cases h : P a <;> simp [h,Nat.add_comm]

/-- The exact clock count of word-defined tests is the count used by
the genuine dependent-block probability tail. -/
theorem actual_clock_block_count_eq_slices {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (l n : ℕ) (test : List ℕ → Prop) (b : Pratt.PrattFKLState P)
    (t : SmoothHistory P hP (smoothBlockLength l n) b) :
    smoothBlocksCount hP l (fun c p => test (smoothHistoryWord hP l c p)) n b
      (smoothBlocksFlatten hP l n b t) =
      ((Finset.range n).filter (fun i =>
        test (((smoothHistoryWord hP (smoothBlockLength l n) b t).drop (i*l)).take l))).card := by
  rw [smoothBlocksCount_from_word_test,list_filter_length_eq_range_getD [] test,
    smoothBlockWords_length,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [actual_clock_block_words_slice hP l n b t i (Finset.mem_range.mp hi), Option.getD_some]

#print axioms actual_clock_block_count_eq_slices
end QuantitativePratt

