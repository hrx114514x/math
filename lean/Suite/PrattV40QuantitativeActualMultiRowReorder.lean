import Suite.PrattV40QuantitativeActualSourceGeometricStep
import Suite.PrattV40QuantitativeActualFixedClockEmbedded

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem sourceStageBlockLength_eq_prefix_cont_add (n μ : ℝ) :
    sourceStageBlockLength n μ =
      (⌈10*Real.log n/μ⌉₊ + ⌊Real.log n/μ⌋₊) +
        sourceMultiPrefixLength n μ (⌈μ⌉₊-1) := by
  unfold sourceStageBlockLength
  omega

theorem actual_source_word_multi_row_reordered {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (n μ eta : ℝ) (b : Pratt.PrattFKLState P) :
    let h := sourceStageBlockLength n μ
    let h' := (⌈10*Real.log n/μ⌉₊ + ⌊Real.log n/μ⌋₊) + sourceMultiPrefixLength n μ (⌈μ⌉₊-1)
    (∑' t : SmoothHistory P hP h b,
      if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP h b t)
      then smoothHistoryWeight hP h b t else 0) =
    (∑' t : SmoothHistory P hP h' b,
      if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP h' b t)
      then smoothHistoryWeight hP h' b t else 0) := by
  intro h h'
  exact smoothHistory_word_event_length_congr hP h h'
    (sourceStageBlockLength_eq_prefix_cont_add n μ) b (sourceMultiWordAdmissible n μ eta)

#print axioms actual_source_word_multi_row_reordered
end
end QuantitativePratt
