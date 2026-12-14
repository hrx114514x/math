import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
noncomputable section

/-- The genuine pivot is the terminal state of each of its overlapping
qualifying suffix windows. -/
theorem splitSmoothHistory_endpoint_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b) :
    let q := splitSmoothHistory hP m k b x
    smoothHistoryEndpoint hP (m+k) b x =
      smoothHistoryEndpoint hP m (smoothHistoryEndpoint hP k b q.1) q.2 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u,t⟩ := x
    let q := splitSmoothHistory hP m k (smoothChoiceNext u) t
    change smoothHistoryEndpoint hP (m+k) (smoothChoiceNext u) t =
      smoothHistoryEndpoint hP m (smoothHistoryEndpoint hP k (smoothChoiceNext u) q.1) q.2
    exact ih _ t

#print axioms splitSmoothHistory_endpoint_eq
end
end QuantitativePratt
