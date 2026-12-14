import Suite.PrattV40QuantitativeMultiWordAdmissible
import Suite.PrattV40QuantitativeLiteralWordIntervalCost
import Suite.PrattV40QuantitativeSourcePrefixWindowTestCount
import Suite.PrattV40QuantitativeSourceContinuationWindowTestCount

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- The deterministic rolling-window tests read the exact same word
as the source single-row block event. -/
theorem source_word_prefix_slice_test_iff (w : List ℕ) (a l : ℕ)
    (n ni eta : ℝ) (hf : a+l ≤ w.length) :
    sourceMultiPrefixWord n ni eta ((w.drop a).take l) ↔
    testWindowPrefixGood (fun i => w[i]?.getD 1) a l (Real.sqrt (Real.log n)) ni eta := by
  simp only [sourceMultiPrefixWord,testWindowPrefixGood]
  rw [literal_list_subword_cost_sum w 1 (fun m : ℕ => Real.log (m:ℝ)) a l hf,
      literal_list_subword_cost_sum w 1 (highPrimeCost (Real.sqrt (Real.log n))) a l hf]

theorem source_word_continuation_slice_test_iff (w : List ℕ) (a s J : ℕ)
    (n eta : ℝ) (hf : a+(s+J) ≤ w.length) :
    sourceMultiContinuationWord n eta s ((w.drop a).take (s+J)) ↔
    testWindowContinuationGood (fun i => w[i]?.getD 1) a s J (Real.sqrt (Real.log n)) (Real.log n) eta := by
  simp only [sourceMultiContinuationWord,testWindowContinuationGood,List.take_take]
  rw [min_eq_left (show s ≤ s+J by omega),
    literal_list_subword_cost_sum w 1 (fun m : ℕ => Real.log (m:ℝ)) a (s+J) hf,
    literal_list_subword_cost_sum w 1 (highPrimeCost (Real.sqrt (Real.log n))) a (s+J) hf,
    literal_list_subword_cost_sum w 1 (fun m : ℕ => Real.log (m:ℝ)) a s (by omega)]

theorem source_word_multiblock_subwords (w : List ℕ) (a K s J N : ℕ) (hNK : N ≤ K) :
    ((((w.drop a).take (K+s+J)).take K).drop (K-N)) =
        (w.drop (a+(K-N))).take N ∧
      (((w.drop a).take (K+s+J)).drop K) =
        (w.drop (a+K)).take (s+J) := by
  constructor
  · rw [List.take_take,min_eq_left (by omega : K ≤ K+s+J),List.drop_take,List.drop_drop]
    rw [show K-(K-N)=N by omega]
  · rw [List.drop_take,List.drop_drop]
    rw [show K+s+J-K=s+J by omega]

#print axioms source_word_prefix_slice_test_iff
#print axioms source_word_continuation_slice_test_iff
#print axioms source_word_multiblock_subwords
end
end QuantitativePratt
