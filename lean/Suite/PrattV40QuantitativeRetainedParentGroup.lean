import Suite.PrattV40QuantitativeActualTargetGroupTag

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceTargetGroupIntoParent {P : Finset ℕ} (n i : ℕ)
    (hT : sourceTargetPrimeInterval n i ⊆ P) : sourceTargetPrimeInterval n i ↪ P where
  toFun := fun p => ⟨p.val,hT p.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun p : P => p.val) h)

theorem source_retained_parent_group_exact {P : Finset ℕ} (n k : ℕ) (hn : 0 < n)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range k)
    (S : ℕ → Finset P)
    (hS : ∀ i ∈ Q,∀ p ∈ S i,p.val ∈ sourceTargetPrimeInterval n i)
    (a : ℕ) (ha : a ∈ Q) :
    (Q.biUnion S).filter (fun p => sourceTargetGroupOf n k p.val = a) = S a := by
  ext p
  constructor
  · intro hp
    obtain ⟨hU,htag⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hU
    have hgi := sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ hi)) (hS i hi p hp)
    rwa [← htag,hgi]
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,ha,hp⟩,
      sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ ha)) (hS a ha p hp)⟩

theorem source_retained_parent_group_disjoint {P : Finset ℕ} (n k : ℕ) (hn : 0 < n)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range k)
    (S : ℕ → Finset P)
    (hS : ∀ i ∈ Q,∀ p ∈ S i,p.val ∈ sourceTargetPrimeInterval n i) :
    (↑Q : Set ℕ).PairwiseDisjoint S := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have h₁ := sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ ha)) (hS a ha p hp)
  have h₂ := sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ hb)) (hS b hb p hq)
  exact hab (h₁.symm.trans h₂)

#print axioms source_retained_parent_group_exact
#print axioms source_retained_parent_group_disjoint
end
end QuantitativePratt
