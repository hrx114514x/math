import Suite.PrattV40QuantitativeActualProjectedBadPivot
import Suite.PrattV40QuantitativeActualNonbadGridKeep

namespace QuantitativePratt
open Classical
noncomputable section

set_option maxHeartbeats 500000 in
/-- A genuinely surviving target group contributes at least half its
actual primes, with all three literal removal properties. -/
theorem source_projected_nonbad_retains_marks {L : Finset ℕ}
    (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
    (M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2))
    (a : SourceBadPivotAssignments L (sourceTargetPrimeInterval n) i)
    (x : TargetDigitGrid (sourceTargetPrimeInterval n i))
    (hGood : ¬ sourceBadProjectedPivotPredicate n k i hn hi U M a x) :
    let T := sourceTargetPrimeInterval n i
    ∃ R : Finset T, T.card ≤ 2*R.card ∧
      (∀ p ∈ R,x p ∉ sourceProjectedSingleMarks n k i hi (U a.1) p) ∧
      (∀ e : T×T,e.1 ∈ R → e.2 ∈ R → e.1.val < e.2.val →
        (x e.1,x e.2) ∉ sourceProjectedPairMarks n k i hi (M a.1) e) ∧
      (∀ (q : T), q ∈ R → ∀ j : Fin i,
        (((Finset.univ : Finset (sourceTargetPrimeInterval n j.val)).filter
          (fun p => (a.2 j p,x q) ∈ M a.1 (sourceEarlierToGlobalOrdered n k i hn hi j p q))).card:ℝ) <
            Real.exp ((93/100)*Real.log (((1000:ℕ)^j.val*n:ℕ):ℝ))) := by
  intro T
  obtain ⟨R,hR,hMarks,hPairs⟩ := source_nonbad_grid_keep T
    (sourceProjectedSingleMarks n k i hi (U a.1))
    (sourceProjectedExtraMarks n k i hn hi (M a.1) a.2)
    (sourceLocalOrderedPrimePairs T) (sourceProjectedPairMarks n k i hi (M a.1)) x hGood
  refine ⟨R,hR,fun p hp => (hMarks p hp).1,?_,?_⟩
  · intro e he₁ he₂ he₃ hm
    have he : e ∈ sourceLocalOrderedPrimePairs T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he₃⟩
    rcases hPairs e he hm with h | h
    · exact h he₁
    · exact h he₂
  · intro q hq j
    have H := (hMarks q hq).2
    unfold sourceProjectedExtraMarks at H
    have K := actual_not_extra_marked_degree (Finset.univ : Finset (Fin i))
      (fun a => sourceTargetPrimeInterval n a.val) (fun _ p => Fin p.val) (fun q : T => Fin q.val)
      (fun a p q => M _ (sourceEarlierToGlobalOrdered n k i hn hi a p q)) a.2
      (fun a => Real.exp ((93/100)*Real.log (((1000:ℕ)^a.val*n:ℕ):ℝ))) q (x q) H j (Finset.mem_univ _)
    convert K using 2
    congr 1
    ext p
    simp only [Finset.mem_filter]

#print axioms source_projected_nonbad_retains_marks
end
end QuantitativePratt
