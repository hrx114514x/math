import Suite.PrattV40QuantitativeActualTargetUnionSetup

namespace QuantitativePratt
open Classical
noncomputable section

def sourceTargetGroupOf (n k p : ℕ) : ℕ :=
  if h : p ∈ sourceTargetPrimeUnion n k then
    Classical.choose (Finset.mem_biUnion.mp h)
  else 0

theorem sourceTargetGroupOf_correct {n k p : ℕ} (hp : p ∈ sourceTargetPrimeUnion n k) :
    sourceTargetGroupOf n k p < k ∧ p ∈ sourceTargetPrimeInterval n (sourceTargetGroupOf n k p) := by
  rw [sourceTargetGroupOf,dif_pos hp]
  have H := Classical.choose_spec (Finset.mem_biUnion.mp hp)
  exact ⟨Finset.mem_range.mp H.1,H.2⟩

theorem sourceTargetGroupOf_eq {n k i p : ℕ} (hn : 0 < n) (hi : i < k)
    (hp : p ∈ sourceTargetPrimeInterval n i) : sourceTargetGroupOf n k p = i := by
  have hU : p ∈ sourceTargetPrimeUnion n k := Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_range.mpr hi,hp⟩
  by_contra! h
  have hA := (sourceTargetGroupOf_correct hU).2
  exact Finset.disjoint_left.mp (source_target_intervals_disjoint hn h) hA hp

/-- Untagging and regrouping the retained subfamilies is exact. -/
theorem source_retained_group_slice_exact (n k : ℕ) (hn : 0 < n)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range k) (S : ℕ → Finset ℕ)
    (hS : ∀ i ∈ Q,S i ⊆ sourceTargetPrimeInterval n i)
    (a : ℕ) (ha : a ∈ Q) :
    (Q.biUnion S).filter (fun p => sourceTargetGroupOf n k p = a) = S a := by
  ext p
  constructor
  · intro hp
    obtain ⟨hU,htag⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hU
    have hgi := sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ hi)) (hS i hi hp)
    rwa [← htag,hgi]
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,ha,hp⟩,
      sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ ha)) (hS a ha hp)⟩

#print axioms source_retained_group_slice_exact
end
end QuantitativePratt
