import Suite.PrattV40QuantitativeBlockHistory
import Suite.PrattV40QuantitativeHistorySplitWords

namespace QuantitativePratt
open Classical
noncomputable section

def smoothBlockWords {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (l : ℕ) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothBlocks P hP l n b → List (List ℕ)
  | 0, _, _ => []
  | n+1, b, p => smoothHistoryWord hP l b p.1 ::
      smoothBlockWords hP l n (smoothHistoryEndpoint hP l b p.1) p.2

theorem smoothBlockWords_length {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l n : ℕ) (b : Pratt.PrattFKLState P) (p : SmoothBlocks P hP l n b) :
    (smoothBlockWords hP l n b p).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [smoothBlockWords,List.length_cons,ih]

theorem smoothBlockWords_each_length {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l n : ℕ) (b : Pratt.PrattFKLState P) (p : SmoothBlocks P hP l n b) :
    ∀ w ∈ smoothBlockWords hP l n b p, w.length = l := by
  induction n generalizing b with
  | zero => simp [smoothBlockWords]
  | succ n ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | ht
    · exact smoothHistoryWord_length hP l b p.1
    · exact ih _ p.2 w ht

theorem smoothBlocksFlatten_word_flatten {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l n : ℕ) (b : Pratt.PrattFKLState P)
    (t : SmoothHistory P hP (smoothBlockLength l n) b) :
    (smoothBlockWords hP l n b (smoothBlocksFlatten hP l n b t)).flatten =
      smoothHistoryWord hP (smoothBlockLength l n) b t := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    let q := splitSmoothHistory hP (smoothBlockLength l n) l b t
    change smoothHistoryWord hP l b q.1 ++
      (smoothBlockWords hP l n (smoothHistoryEndpoint hP l b q.1)
        (smoothBlocksFlatten hP l n (smoothHistoryEndpoint hP l b q.1) q.2)).flatten = _
    rw [ih]
    exact (splitSmoothHistory_word_append hP (smoothBlockLength l n) l b t).symm

theorem smoothBlocksCount_from_word_test {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l n : ℕ) (test : List ℕ → Prop) (b : Pratt.PrattFKLState P) (t : SmoothBlocks P hP l n b) :
    smoothBlocksCount hP l (fun c p => test (smoothHistoryWord hP l c p)) n b t =
      ((smoothBlockWords hP l n b t).filter (fun w => decide (test w))).length := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [smoothBlocksCount,smoothBlockWords,List.filter_cons]
    by_cases h : test (smoothHistoryWord hP l b t.1) <;> simp [h,ih]
    omega

#print axioms smoothBlocksFlatten_word_flatten
#print axioms smoothBlocksCount_from_word_test
end
end QuantitativePratt

