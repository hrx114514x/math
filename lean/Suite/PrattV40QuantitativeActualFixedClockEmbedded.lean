import Suite.PrattV40QuantitativeActualRawClock

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

theorem smoothHistory_word_event_length_congr {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (a b : ℕ) (h : a = b) (start : Pratt.PrattFKLState P) (E : List ℕ → Prop) :
    (∑' t : SmoothHistory P hP a start, if E (smoothHistoryWord hP a start t)
      then smoothHistoryWeight hP a start t else 0) =
    (∑' t : SmoothHistory P hP b start, if E (smoothHistoryWord hP b start t)
      then smoothHistoryWeight hP b start t else 0) := by
  subst b
  rfl

/-- The actual uniform tail of a clock embedded in an arbitrary full
history length, including an incomplete last block. -/
theorem actual_fixed_clock_count_embedded {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (l n k r h : ℕ) (start : Pratt.PrattFKLState P)
    (test : List ℕ → Prop) (β : ℝ≥0∞)
    (hfit : r+n*l ≤ h)
    (hMass : ∀ c, actualBlockCountEventMass hP l
      (fun q u => test (smoothHistoryWord hP l q u)) n k c ≤ β) :
    (∑' t : SmoothHistory P hP h start,
      if k ≤ ((Finset.range n).filter (fun i => test
        (((smoothHistoryWord hP h start t).drop (r+i*l)).take l))).card
      then smoothHistoryWeight hP h start t else 0) ≤ β := by
  let L := smoothBlockLength l n
  let d := h-(r+n*l)
  have hEq : h = d+(L+r) := by
    dsimp [d,L]
    rw [smoothBlockLength_eq]
    omega
  let E := fun w : List ℕ => k ≤ ((Finset.range n).filter
      (fun i => test ((w.drop (r+i*l)).take l))).card
  change (∑' t : SmoothHistory P hP h start, if E (smoothHistoryWord hP h start t)
      then smoothHistoryWeight hP h start t else 0) ≤ β
  have ht := smoothHistory_word_event_length_congr hP h (d+(L+r)) hEq start E
  refine le_trans ?_ (actual_middle_clock_word_count_bound hP l n k r d start test β hMass)
  refine le_of_eq ?_
  refine Eq.trans ?_ (ht.trans ?_)
  · apply tsum_congr
    intro t
    by_cases hx : E (smoothHistoryWord hP h start t)
    · simp only [if_pos hx]
    · simp only [if_neg hx]
  · apply tsum_congr
    intro t
    dsimp only [L] at t ⊢
    by_cases hx : E (smoothHistoryWord hP (d+(smoothBlockLength l n+r)) start t)
    · have hy := hx
      dsimp only [E] at hy
      simp only [if_pos hx, if_pos hy]
    · have hy := hx
      dsimp only [E] at hy
      simp only [if_neg hx, if_neg hy]

#print axioms actual_fixed_clock_count_embedded
end
end QuantitativePratt

