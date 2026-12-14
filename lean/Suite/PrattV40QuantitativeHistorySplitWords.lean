import Suite.PrattV40QuantitativeHistorySplit
import Suite.PrattV40QuantitativeLiteralLight

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem splitSmoothHistory_word_append {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b) :
    let q := splitSmoothHistory hP m k b x
    smoothHistoryWord hP (m+k) b x = smoothHistoryWord hP k b q.1 ++
      smoothHistoryWord hP m (smoothHistoryEndpoint hP k b q.1) q.2 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u,t⟩ := x
    let q := splitSmoothHistory hP m k (smoothChoiceNext u) t
    change smoothChoiceMultiplier u :: smoothHistoryWord hP (m+k) (smoothChoiceNext u) t =
      smoothChoiceMultiplier u :: (smoothHistoryWord hP k (smoothChoiceNext u) q.1 ++
        smoothHistoryWord hP m (smoothHistoryEndpoint hP k (smoothChoiceNext u) q.1) q.2)
    exact congrArg (List.cons (smoothChoiceMultiplier u)) (ih _ t)

theorem splitSmoothHistory_word_take {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b) :
    (smoothHistoryWord hP (m+k) b x).take k =
      smoothHistoryWord hP k b (splitSmoothHistory hP m k b x).1 := by
  rw [splitSmoothHistory_word_append hP m k b x]
  have h := smoothHistoryWord_length hP k b (splitSmoothHistory hP m k b x).1
  simp [List.take_append, h]

#print axioms splitSmoothHistory_word_append
#print axioms splitSmoothHistory_word_take
end
end QuantitativePratt
