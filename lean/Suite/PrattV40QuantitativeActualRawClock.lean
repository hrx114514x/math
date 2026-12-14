import Suite.PrattV40QuantitativeHistorySplitWords
import Suite.PrattV40QuantitativeActualMiddleClock
import Suite.PrattV40QuantitativeClockCountSlices

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

theorem splitSmoothHistory_word_drop {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b) :
    let q := splitSmoothHistory hP m k b x
    (smoothHistoryWord hP (m+k) b x).drop k =
      smoothHistoryWord hP m (smoothHistoryEndpoint hP k b q.1) q.2 := by
  intro q
  rw [splitSmoothHistory_word_append hP m k b x]
  let W := smoothHistoryWord hP k b q.1
  have h := smoothHistoryWord_length hP k b q.1
  have hh := List.drop_append (l₁ := W)
    (l₂ := smoothHistoryWord hP m (smoothHistoryEndpoint hP k b q.1) q.2) 0
  change W.length = k at h
  rw [h,Nat.add_zero,List.drop_zero] at hh
  exact hh

theorem splitSmoothHistory_middle_word_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a l d : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (d+(l+a)) b) :
    let e := (splitSmoothHistory hP d (l+a) b x).1
    let q := splitSmoothHistory hP l a b e
    ((smoothHistoryWord hP (d+(l+a)) b x).take (l+a)).drop a =
      smoothHistoryWord hP l (smoothHistoryEndpoint hP a b q.1) q.2 := by
  intro e q
  rw [splitSmoothHistory_word_take hP d (l+a) b x]
  exact splitSmoothHistory_word_drop hP l a b e


theorem middle_clock_take_drop_exact {α : Type*} (W : List α) (a l n i : ℕ) (hi : i < n) :
    ((((W.take (smoothBlockLength l n+a)).drop a).drop (i*l)).take l) =
      ((W.drop (a+i*l)).take l) := by
  rw [List.drop_drop,List.drop_take,List.take_take,smoothBlockLength_eq]
  have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  have hL : l ≤ n*l+a-(a+i*l) := by omega
  rw [min_eq_left hL]

/-- The actual probability bound on clock counts stated on the literal
windows of the full multiplier word, not on an auxiliary sample space. -/
theorem actual_middle_clock_word_count_bound {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (l n k a d : ℕ) (b : Pratt.PrattFKLState P) (test : List ℕ → Prop) (β : ℝ≥0∞)
    (h : ∀ c, actualBlockCountEventMass hP l
      (fun q u => test (smoothHistoryWord hP l q u)) n k c ≤ β) :
    let L := smoothBlockLength l n
    (∑' t : SmoothHistory P hP (d+(L+a)) b,
      if k ≤ ((Finset.range n).filter (fun i => test
        (((smoothHistoryWord hP (d+(L+a)) b t).drop (a+i*l)).take l))).card
      then smoothHistoryWeight hP (d+(L+a)) b t else 0) ≤ β := by
  intro L
  have H := actual_middle_clock_uniform hP l (fun q u => test (smoothHistoryWord hP l q u)) n k a d b β h
  refine le_trans ?_ H
  apply le_of_eq
  apply tsum_congr
  intro t
  let e := (splitSmoothHistory hP d (L+a) b t).1
  let p := splitSmoothHistory hP L a b e
  have hE : actualClockWindowEvent hP l (fun q u => test (smoothHistoryWord hP l q u))
      n k (smoothHistoryEndpoint hP a b p.1) p.2 ↔
      k ≤ ((Finset.range n).filter (fun i => test
        (((smoothHistoryWord hP (d+(L+a)) b t).drop (a+i*l)).take l))).card := by
    unfold actualClockWindowEvent
    rw [actual_clock_block_count_eq_slices]
    have hword := splitSmoothHistory_middle_word_eq hP a L d b t
    change ((smoothHistoryWord hP (d+(L+a)) b t).take (L+a)).drop a =
      smoothHistoryWord hP L (smoothHistoryEndpoint hP a b p.1) p.2 at hword
    rw [← hword]
    have hFilt : (Finset.range n).filter (fun i => test
        (((((smoothHistoryWord hP (d+(L+a)) b t).take (L+a)).drop a).drop (i*l)).take l)) =
      (Finset.range n).filter (fun i => test
        (((smoothHistoryWord hP (d+(L+a)) b t).drop (a+i*l)).take l)) := by
      ext i
      by_cases hi : i < n
      · simp only [Finset.mem_filter,Finset.mem_range,hi,true_and]
        rw [middle_clock_take_drop_exact _ a l n i hi]
      · simp [hi]
    rw [hFilt]
  exact if_congr hE.symm rfl rfl

#print axioms splitSmoothHistory_middle_word_eq
#print axioms actual_middle_clock_word_count_bound
end
end QuantitativePratt

