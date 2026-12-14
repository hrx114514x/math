import Suite.PrattV40QuantitativeMultiWordAdmissible
import Suite.PrattV40QuantitativeLiteralMultiFinal
import Suite.PrattV40QuantitativeFiniteSubeventLift
import Suite.PrattV40QuantitativeCanonicalPrefix
import Suite.PrattV40QuantitativeActualRawClock
import Suite.PrattV40QuantitativeMultiContinuation

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 700000 in
/-- Original §5 source event, on the countable complete path space.
This assembly consumes exactly the bad-window and nonexceptional
continuation estimates; it does not assert those remaining tests. -/
theorem actual_literal_multi_block_conditional {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P) (b : Pratt.PrattFKLState P)
    (n μ eta : ℝ) (hn : 0 < n)
    (I : Finset ℕ) :
    let k := ⌈μ⌉₊
    let K := sourceMultiPrefixLength n μ (k-1)
    let s := ⌈10*Real.log n/μ⌉₊
    let J := ⌊Real.log n/μ⌋₊
    let m := s+J
    let Pr := SmoothHistory P hP K b
    let Q := fun x : Pr =>
      k ≤ 2*((Finset.range k).filter (fun i => sourceMultiPrefixWord n ((1000:ℝ)^i*n) eta
          ((smoothHistoryWord hP K b x).drop (K-sourceMultiPrefixLength n μ i)))).card
    ∀ (B : ℕ → Pr → Prop) (β : ℕ → ℝ≥0∞),
      (∑ i ∈ I,β i) ≤ ENNReal.ofReal (1/67108864) →
      (∀ i ∈ I, (∑' t : Pr,if B i t then smoothHistoryWeight hP K b t else 0) ≤ β i) →
      (∀ x : Pr, Q x → (∀ i ∈ I, ¬B i x) →
        let c := smoothHistoryEndpoint hP K b x
        (∑' t : SmoothHistory P hP m c, if SourceMultiContinuationBudget hP m c n eta s t
          then smoothHistoryWeight hP m c t else 0) ≤ ENNReal.ofReal (1-1/33554432)) →
      (∑' t : SmoothHistory P hP (m+K) b,
        if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (m+K) b t)
        then smoothHistoryWeight hP (m+K) b t else 0) ≤ ENNReal.ofReal (1-1/67108864) := by
  intro k K s J m Pr Q B β hβ hB hGood
  apply actual_history_event_bound_of_finite_subevents
  intro X hX
  let W := X.image (fun t => (splitSmoothHistory hP m K b t).1)
  let ep := smoothHistoryEndpoint hP K b
  let F (x : Pr) := (sourceLightFinset hP h2 m (ep x) n ((Real.log n)^2) (eta*Real.log n)).filter
    (fun t => SourceMultiContinuationBudget hP m (ep x) n eta s t)
  let Z := fun i => W.filter (B i)
  have hQ (x : Pr) (hx : x ∈ W) : Q x := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    have hh := (hX t ht).2.1
    change Q ((splitSmoothHistory hP m K b t).1)
    dsimp only [Q]
    rw [← splitSmoothHistory_word_take hP m K b t]
    exact hh
  have hF (t) (ht : t ∈ X) : let q := splitSmoothHistory hP m K b t; q.1 ∈ W ∧ q.2 ∈ F q.1 := by
    let q := splitSmoothHistory hP m K b t
    refine ⟨Finset.mem_image_of_mem _ ht,?_⟩
    have ht' := (hX t ht).2.2
    change sourceMultiContinuationWord n eta s ((smoothHistoryWord hP (m+K) b t).drop K) at ht'
    rw [splitSmoothHistory_word_drop hP m K b t] at ht'
    apply Finset.mem_filter.mpr
    refine ⟨?_,ht'⟩
    exact (mem_sourceLightFinset hP h2 m _ _ _ _ _).mpr
      (source_multi_continuation_implies_light hP m _ n eta s hn _ ht')
  apply actual_multi_final_finite_assembly hP m K b W F X I Z hF β hβ
  · intro i hi
    have hh := ENNReal.sum_le_tsum W (f := fun t => if B i t then smoothHistoryWeight hP K b t else 0)
    rw [← Finset.sum_filter] at hh
    exact hh.trans (hB i hi)
  · intro x hx hnZ
    have hNot (i : ℕ) (hi : i ∈ I) : ¬B i x :=
      fun hh => hnZ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hx,hh⟩⟩)
    have hh := ENNReal.sum_le_tsum (F x) (f := fun t =>
      if SourceMultiContinuationBudget hP m (ep x) n eta s t then smoothHistoryWeight hP m (ep x) t else 0)
    have hEq : (∑ u ∈ F x, smoothHistoryWeight hP m (ep x) u) =
        ∑ u ∈ F x, if SourceMultiContinuationBudget hP m (ep x) n eta s u
          then smoothHistoryWeight hP m (ep x) u else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      exact (if_pos (Finset.mem_filter.mp hu).2).symm
    exact hEq.le.trans (hh.trans (hGood x (hQ x hx) hNot))

#print axioms actual_literal_multi_block_conditional
end
end QuantitativePratt

