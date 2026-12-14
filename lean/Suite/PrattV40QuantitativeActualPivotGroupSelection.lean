import Suite.PrattV40QuantitativeProjectedNonbadRetention
import Suite.PrattV40QuantitativeActualTargetUnionSetup

namespace QuantitativePratt
open Classical
noncomputable section

def sourceActualEarlierDigits {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (n i : ℕ) (hT : ∀ j < i,sourceTargetPrimeInterval n j ⊆ P)
    (b : Pratt.PrattFKLState P) : SourceEarlierAssignments (sourceTargetPrimeInterval n) i :=
  fun j => actualTargetDigits hP _ (hT j.val j.isLt) b

theorem source_surviving_actual_pivot_group {P L : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hLP : L ⊆ P)
    (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (hT : ∀ j < k,sourceTargetPrimeInterval n j ⊆ P) (b : Pratt.PrattFKLState P)
    (U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
    (M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)) :
    let T := sourceTargetPrimeInterval n i
    let c := restrictFKLState hLP b
    let B := sourceExtendedBadAssignmentGrid T (sourceBadProjectedPivotPredicate n k i hn hi U M)
    actualTargetVector T (hT i hi) b ∉ B →
    let x := actualTargetDigits hP T (hT i hi) b
    ∃ R : Finset T, T.card ≤ 2*R.card ∧
      (∀ p ∈ R,x p ∉ sourceProjectedSingleMarks n k i hi (U c) p) ∧
      (∀ e : T×T,e.1 ∈ R → e.2 ∈ R → e.1.val < e.2.val →
        (x e.1,x e.2) ∉ sourceProjectedPairMarks n k i hi (M c) e) ∧
      (∀ (q : T), q ∈ R → ∀ j : Fin i,
        (((Finset.univ : Finset (sourceTargetPrimeInterval n j.val)).filter
          (fun p => ((actualTargetDigits hP _ (hT j.val (j.isLt.trans hi)) b) p,x q) ∈
            M c (sourceEarlierToGlobalOrdered n k i hn hi j p q))).card:ℝ) <
            Real.exp ((93/100)*Real.log (((1000:ℕ)^j.val*n:ℕ):ℝ))) := by
  intro T c B hGood x
  let a : SourceBadPivotAssignments L (sourceTargetPrimeInterval n) i :=
    (c,sourceActualEarlierDigits hP n i (fun j hj => hT j (hj.trans hi)) b)
  have he := actualTargetVector_extended_bad_assignment_iff hP T (hT i hi) b
    (sourceBadProjectedPivotPredicate n k i hn hi U M)
  have hx : ¬ sourceBadProjectedPivotPredicate n k i hn hi U M a x := fun h =>
    hGood (he.mpr ⟨a,h⟩)
  exact source_projected_nonbad_retains_marks n k i hn hi U M a x hx

#print axioms source_surviving_actual_pivot_group
end
end QuantitativePratt
