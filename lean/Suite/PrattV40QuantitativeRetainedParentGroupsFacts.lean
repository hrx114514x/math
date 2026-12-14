import Suite.PrattV40QuantitativeParentRetainedPivot
import Suite.PrattV40QuantitativeParentPairMarkPredicate

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceRetainedParentGroups {P L : Finset ℕ}
    {hP : ∀ p ∈ P,p.Prime} {hLP : L ⊆ P} {n k : ℕ} {hn : 0 < n}
    {Q : Finset ℕ} {hQ : Q ⊆ Finset.range k}
    {hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P} {b : Pratt.PrattFKLState P}
    {U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val)}
    {M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)}
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M) (i : ℕ) : Finset P :=
  if hi : i<k then (A.keep i).map (sourceTargetGroupIntoParent n i (hT i hi)) else ∅

theorem source_retained_parent_groups_subset {P L : Finset ℕ}
    {hP : ∀ p ∈ P,p.Prime} {hLP : L ⊆ P} {n k : ℕ} {hn : 0 < n}
    {Q : Finset ℕ} {hQ : Q ⊆ Finset.range k}
    {hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P} {b : Pratt.PrattFKLState P}
    {U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val)}
    {M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)}
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M)
    (i : ℕ) (hi : i ∈ Q) (p : P) (hp : p ∈ sourceRetainedParentGroups A i) :
    p.val ∈ sourceTargetPrimeInterval n i := by
  rw [sourceRetainedParentGroups,dif_pos (Finset.mem_range.mp (hQ hi))] at hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  exact q.property

theorem source_retained_parent_groups_card {P L : Finset ℕ}
    {hP : ∀ p ∈ P,p.Prime} {hLP : L ⊆ P} {n k : ℕ} {hn : 0 < n}
    {Q : Finset ℕ} {hQ : Q ⊆ Finset.range k}
    {hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P} {b : Pratt.PrattFKLState P}
    {U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val)}
    {M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)}
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M)
    (i : ℕ) (hi : i ∈ Q) :
    (sourceTargetPrimeInterval n i).card ≤ 2*(sourceRetainedParentGroups A i).card ∧
      (sourceRetainedParentGroups A i).card ≤ (sourceTargetPrimeInterval n i).card := by
  rw [sourceRetainedParentGroups,dif_pos (Finset.mem_range.mp (hQ hi)),Finset.card_map]
  exact ⟨A.half i hi,by simpa using Finset.card_le_card (Finset.subset_univ (A.keep i))⟩

#print axioms source_retained_parent_groups_subset
#print axioms source_retained_parent_groups_card
end
end QuantitativePratt
