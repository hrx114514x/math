import Suite.PrattV40QuantitativeMultiBadPrefix
import Suite.PrattV40QuantitativeCountableWindow
import Suite.PrattV40QuantitativeFiniteSubeventLift
import Suite.PrattV40QuantitativeActualRawClock
import Suite.PrattV40QuantitativeMultiWordAdmissible
import Suite.PrattV40QuantitativeHistorySplitEndpoint

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 400000 in
/-- Direct countable form of the §5 exceptional pivot bound for any
actual qualifying suffix of a prefix word. -/
theorem actual_multi_bad_pivot_full_prefix (eta : ℝ) (hη : 0 < eta) :
    ∀ᶠ s : ℕ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (K N : ℕ) (b : Pratt.PrattFKLState P) (base : ℝ) (T : Finset ℕ) (hT : T ⊆ P)
      (D : Finset (ℕ → ℕ)), N ≤ K → 0 < base → base ≤ s →
      (∀ p ∈ T,s < p ∧ p ≤ 2*s) →
      (D.card:ℝ) ≤ ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(s:ℝ)/30) →
      (∑' t : SmoothHistory P hP K b,
        if sourceMultiPrefixWord base s eta ((smoothHistoryWord hP K b t).drop (K-N)) ∧
          actualTargetVector T hT (smoothHistoryEndpoint hP K b t) ∈ D
        then smoothHistoryWeight hP K b t else 0) ≤
          ENNReal.ofReal (2*Real.exp ((4*eta-1/30)*s)) := by
  filter_upwards [actual_multi_prefix_bad_cost eta hη] with s hBad
  intro P hP h2 K N b base T hT D hNK hbase hsc hT' hD
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hNK
  rw [Nat.add_sub_cancel_left]
  let E (c : Pratt.PrattFKLState P) (t : SmoothHistory P hP N c) :=
    SourceMultiPrefixBudget hP N c base s eta t ∧
      actualTargetVector T hT (smoothHistoryEndpoint hP N c t) ∈ D
  let β := ENNReal.ofReal (2*Real.exp ((4*eta-1/30)*s))
  have hLocal (c : Pratt.PrattFKLState P) : (∑' t : SmoothHistory P hP N c,
      @ite ℝ≥0∞ (E c t) (Classical.propDecidable _) (smoothHistoryWeight hP N c t) 0) ≤ β := by
    apply actual_history_event_bound_of_finite_subevents
    intro X hX
    have H := hBad P hP h2 N c base T hT X D hbase hsc hT'
      (fun t ht => (hX t ht).1) hD
    have he : X.filter (fun t =>
      actualTargetVector T hT (smoothHistoryEndpoint hP N c t) ∈ D) = X :=
      Finset.filter_eq_self.mpr (fun t ht => (hX t ht).2)
    rwa [he] at H
  have hRow := actual_history_suffix_event_uniform hP N a b E β hLocal
  refine le_trans ?_ hRow
  apply ENNReal.tsum_le_tsum
  intro t
  let q := splitSmoothHistory hP N a b t
  have hw := splitSmoothHistory_word_drop hP N a b t
  have hs := splitSmoothHistory_endpoint_eq hP N a b t
  have e : (sourceMultiPrefixWord base s eta ((smoothHistoryWord hP (N+a) b t).drop a) ∧
      actualTargetVector T hT (smoothHistoryEndpoint hP (N+a) b t) ∈ D) ↔
      E (smoothHistoryEndpoint hP a b q.1) q.2 := by
    rw [hw,hs]
    rfl
  by_cases h : E (smoothHistoryEndpoint hP a b q.1) q.2
  · have hr : E (smoothHistoryEndpoint hP a b ((splitSmoothHistory hP N a b) t).1)
        ((splitSmoothHistory hP N a b) t).2 := h
    simp only [if_pos hr,if_pos (e.mpr h),le_refl]
  · simp only [if_neg (fun hx => h (e.mp hx))]
    exact zero_le _

#print axioms actual_multi_bad_pivot_full_prefix
end
end QuantitativePratt
