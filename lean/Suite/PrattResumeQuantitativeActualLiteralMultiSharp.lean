import Suite.PrattResumeQuantitativeActualSharpExceptionMixture
import Suite.PrattV40QuantitativeActualLiteralMultiBlock

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1900000

/-- The exact source word event on the genuine full smooth process,
now retaining the sharp deficit-weighted loss from bad pivots.
The prefix Bad can be a positive multiplicity of overlapping windows. -/
theorem actual_literal_multi_block_sharp_exception {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (b : Pratt.PrattFKLState P)
    (n μ eta : ℝ) (γ β : ℝ≥0∞) (hγ : γ≤1) :
    let k := ⌈μ⌉₊
    let K := sourceMultiPrefixLength n μ (k-1)
    let s := ⌈10*Real.log n/μ⌉₊
    let J := ⌊Real.log n/μ⌋₊
    let m := s+J
    let Pr := SmoothHistory P hP K b
    let Qual := fun x : Pr =>
      k≤2*((Finset.range k).filter (fun i=>sourceMultiPrefixWord n ((1000:ℝ)^i*n) eta
        ((smoothHistoryWord hP K b x).drop (K-sourceMultiPrefixLength n μ i)))).card
    ∀ Bad : Pr→Prop,
    (∑' x : Pr,if Bad x then smoothHistoryWeight hP K b x else 0)≤β →
    (∀ x : Pr,Qual x → ¬Bad x →
      let c := smoothHistoryEndpoint hP K b x
      (∑' t : SmoothHistory P hP m c,
        if SourceMultiContinuationBudget hP m c n eta s t then smoothHistoryWeight hP m c t else 0)≤γ) →
    (∑' t : SmoothHistory P hP (m+K) b,
      if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (m+K) b t)
      then smoothHistoryWeight hP (m+K) b t else 0)≤γ+(1-γ)*β := by
  intro k K s J m Pr Qual Bad hBad hGood
  let E (x : Pr) (y : SmoothHistory P hP m (smoothHistoryEndpoint hP K b x)) :=
    Qual x ∧ SourceMultiContinuationBudget hP m (smoothHistoryEndpoint hP K b x) n eta s y
  have row (x : Pr) (hx : ¬Bad x) :
      (∑' y : SmoothHistory P hP m (smoothHistoryEndpoint hP K b x),
        @ite ℝ≥0∞ (E x y) (Classical.propDecidable _) (smoothHistoryWeight hP m (smoothHistoryEndpoint hP K b x) y) 0)
        ≤ γ := by
    by_cases Q : Qual x
    · refine le_trans ?_ (hGood x Q hx)
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases C : SourceMultiContinuationBudget hP m (smoothHistoryEndpoint hP K b x) n eta s y
      · exact (if_pos (show E x y from ⟨Q,C⟩)).trans_le (if_pos C).symm.le
      · exact (if_neg (fun e : E x y=>C e.2)).trans_le (if_neg C).symm.le
    · have H (y : SmoothHistory P hP m (smoothHistoryEndpoint hP K b x)) : ¬E x y := fun h=>Q h.1
      simp only [if_neg (H _),tsum_zero,zero_le]
  refine le_trans ?_ (actual_history_sharp_exception_mixture hP m K b Bad E γ β hγ hBad row)
  apply ENNReal.tsum_le_tsum
  intro t
  let z := splitSmoothHistory hP m K b t
  by_cases ht : sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (m+K) b t)
  · have ht' :
        k ≤ 2*((Finset.range k).filter (fun i=>sourceMultiPrefixWord n ((1000:ℝ)^i*n) eta
          (((smoothHistoryWord hP (m+K) b t).take K).drop (K-sourceMultiPrefixLength n μ i)))).card ∧
        sourceMultiContinuationWord n eta s ((smoothHistoryWord hP (m+K) b t).drop K) := ht.2
    rw [splitSmoothHistory_word_take hP m K b t,splitSmoothHistory_word_drop hP m K b t] at ht'
    have he : E z.1 z.2 := ht'
    simp only [if_pos ht,if_pos he,z,le_refl]
  · rw [if_neg ht]
    exact zero_le _

#print axioms actual_literal_multi_block_sharp_exception
end
end QuantitativePratt
