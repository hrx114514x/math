import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- The full §5 event need not itself be finite: only some prefix
windows are light. A bound uniform over all finite subevents therefore
extends to the true countable event without any finiteness assumption. -/
theorem actual_history_event_bound_of_finite_subevents {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k : ℕ) (b : Pratt.PrattFKLState P)
    (E : SmoothHistory P hP k b → Prop) (C : ℝ≥0∞)
    (h : ∀ X : Finset (SmoothHistory P hP k b), (∀ t ∈ X, E t) →
      (∑ t ∈ X,smoothHistoryWeight hP k b t) ≤ C) :
    (∑' t : SmoothHistory P hP k b, if E t then smoothHistoryWeight hP k b t else 0) ≤ C := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro X
  rw [← Finset.sum_filter]
  exact h (X.filter E) (fun t ht => (Finset.mem_filter.mp ht).2)

#print axioms actual_history_event_bound_of_finite_subevents
end
end QuantitativePratt

