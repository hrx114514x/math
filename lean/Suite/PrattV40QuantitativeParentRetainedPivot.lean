import Suite.PrattV40QuantitativeActualPivotGroupSelection
import Suite.PrattV40QuantitativeRetainedParentGroup

namespace QuantitativePratt
open Classical
noncomputable section

structure SourceParentRetainedAtPivot {P L : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hLP : L ⊆ P)
    (n k : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Finset.range k)
    (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P)
    (b : Pratt.PrattFKLState P)
    (U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
    (M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)) where
  keep : ∀ i,Finset (sourceTargetPrimeInterval n i)
  half : ∀ i ∈ Q,(sourceTargetPrimeInterval n i).card ≤ 2*(keep i).card
  single : ∀ i (hi : i ∈ Q) (p : sourceTargetPrimeInterval n i), p ∈ keep i →
    (actualTargetDigits hP _ (hT i (Finset.mem_range.mp (hQ hi))) b) p ∉
      sourceProjectedSingleMarks n k i (Finset.mem_range.mp (hQ hi)) (U (restrictFKLState hLP b)) p
  internal : ∀ i (hi : i ∈ Q) (e : sourceTargetPrimeInterval n i × sourceTargetPrimeInterval n i),
    e.1 ∈ keep i → e.2 ∈ keep i → e.1.val < e.2.val →
    (let x := actualTargetDigits hP _ (hT i (Finset.mem_range.mp (hQ hi))) b
     (x e.1,x e.2) ∉ sourceProjectedPairMarks n k i (Finset.mem_range.mp (hQ hi))
        (M (restrictFKLState hLP b)) e)
  earlier : ∀ i (hi : i ∈ Q) (q : sourceTargetPrimeInterval n i), q ∈ keep i →
    ∀ j : Fin i,
      (let x := actualTargetDigits hP _ (hT i (Finset.mem_range.mp (hQ hi))) b
       let y := actualTargetDigits hP _ (hT j.val (j.isLt.trans (Finset.mem_range.mp (hQ hi)))) b
       (((Finset.univ : Finset (sourceTargetPrimeInterval n j.val)).filter
          (fun p => (y p,x q) ∈ M (restrictFKLState hLP b)
            (sourceEarlierToGlobalOrdered n k i hn (Finset.mem_range.mp (hQ hi)) j p q))).card:ℝ) <
          Real.exp ((93/100)*Real.log (((1000:ℕ)^j.val*n:ℕ):ℝ)))

theorem source_build_retained_at_actual_pivot {P L : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hLP : L ⊆ P)
    (n k : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Finset.range k)
    (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P)
    (b : Pratt.PrattFKLState P)
    (U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
    (M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2))
    (hGood : ∀ i (hi : i ∈ Q),
      actualTargetVector (sourceTargetPrimeInterval n i) (hT i (Finset.mem_range.mp (hQ hi))) b ∉
        sourceExtendedBadAssignmentGrid (sourceTargetPrimeInterval n i)
          (sourceBadProjectedPivotPredicate n k i hn (Finset.mem_range.mp (hQ hi)) U M)) :
    Nonempty (SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M) := by
  have H (i : ℕ) (hi : i ∈ Q) :=
    source_surviving_actual_pivot_group hP hLP n k i hn (Finset.mem_range.mp (hQ hi)) hT b U M (hGood i hi)
  let S (i : ℕ) : Finset (sourceTargetPrimeInterval n i) :=
    if hi : i ∈ Q then Classical.choose (H i hi) else ∅
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · intro i hi
    simpa only [S,dif_pos hi] using (Classical.choose_spec (H i hi)).1
  · intro i hi p hp
    exact (Classical.choose_spec (H i hi)).2.1 p (by simpa only [S,dif_pos hi] using hp)
  · intro i hi e he₁ he₂ he₃
    exact (Classical.choose_spec (H i hi)).2.2.1 e (by simpa only [S,dif_pos hi] using he₁)
      (by simpa only [S,dif_pos hi] using he₂) he₃
  · intro i hi q hq j
    exact (Classical.choose_spec (H i hi)).2.2.2 q (by simpa only [S,dif_pos hi] using hq) j

#print axioms source_build_retained_at_actual_pivot
end
end QuantitativePratt
