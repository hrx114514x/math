import Suite.PrattV40QuantitativeRetainedParentGroupsFacts

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

variable {P L : Finset ℕ}
    {hP : ∀ p ∈ P,p.Prime} {hLP : L ⊆ P} {n k : ℕ} {hn : 0 < n}
    {Q : Finset ℕ} {hQ : Q ⊆ Finset.range k}
    {hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P} {b : Pratt.PrattFKLState P}
    {U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val)}
    {M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)}

theorem source_retained_member_in_global {p : P}
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M)
    {i : ℕ} (hi : i ∈ Q) (hp : p ∈ sourceRetainedParentGroups A i) :
    p.val ∈ sourceTargetPrimeUnion n k :=
  Finset.mem_biUnion.mpr ⟨i,hQ hi,source_retained_parent_groups_subset A i hi p hp⟩

theorem source_retained_parent_single_unmarked
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M)
    (i : ℕ) (hi : i ∈ Q) (p : P) (hp : p ∈ sourceRetainedParentGroups A i) :
    sourceParentPivotDigit hP b p ∉
      U (restrictFKLState hLP b) ⟨p.val,source_retained_member_in_global A hi hp⟩ := by
  rw [sourceRetainedParentGroups,dif_pos (Finset.mem_range.mp (hQ hi))] at hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  exact A.single i hi q hq

theorem source_retained_parent_internal_unmarked
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M)
    (i : ℕ) (hi : i ∈ Q) (p q : P) (hp : p ∈ sourceRetainedParentGroups A i)
    (hq : q ∈ sourceRetainedParentGroups A i) (h : p.val < q.val) :
    ¬sourceIsParentMarkedPair hP b (M (restrictFKLState hLP b)) p q := by
  have hpw := source_retained_member_in_global A hi hp
  have hqw := source_retained_member_in_global A hi hq
  have hne : p ≠ q := fun e => h.ne (congrArg Subtype.val e)
  rw [sourceIsParentMarkedPair_known hP b _ p q hpw hqw hne]
  rw [sourceRetainedParentGroups,dif_pos (Finset.mem_range.mp (hQ hi))] at hp hq
  obtain ⟨p',hp',rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨q',hq',rfl⟩ := Finset.mem_map.mp hq
  have h := A.internal i hi (p',q') hp' hq' h
  dsimp only at h
  rw [sourceProjectedPairMarks,dif_pos (fun e => hne (congrArg (sourceTargetGroupIntoParent n i _) e))] at h
  exact h

theorem source_retained_parent_earlier_degree
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M)
    (a b' : ℕ) (ha : a ∈ Q) (hb : b' ∈ Q) (hab : a < b')
    (q : P) (hq : q ∈ sourceRetainedParentGroups A b') :
    (((sourceRetainedParentGroups A a).filter
      (fun p => sourceIsParentMarkedPair hP b (M (restrictFKLState hLP b)) p q)).card:ℝ) <
        Real.exp ((93/100)*Real.log (((1000:ℕ)^a*n:ℕ):ℝ)) := by
  have hak := Finset.mem_range.mp (hQ ha)
  have hbk := Finset.mem_range.mp (hQ hb)
  have hQw := source_retained_member_in_global A hb hq
  rw [sourceRetainedParentGroups,dif_pos hbk] at hq
  obtain ⟨q',hq',rfl⟩ := Finset.mem_map.mp hq
  let j : Fin b' := ⟨a,hab⟩
  let H := A.earlier b' hb q' hq' j
  rw [sourceRetainedParentGroups,dif_pos hak,Finset.filter_map,Finset.card_map]
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans_lt H
  intro p hp
  obtain ⟨hpR,hpB⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hPw : p.val ∈ sourceTargetPrimeUnion n k := (sourceLocalToGlobalPrime n k a hak p).property
  have hpq : sourceTargetGroupIntoParent n a (hT a hak) p ≠
      sourceTargetGroupIntoParent n b' (hT b' hbk) q' := by
    intro he
    exact (source_target_intervals_ordered hn hab p.property q'.property).ne (congrArg Subtype.val he)
  change sourceIsParentMarkedPair hP b (M (restrictFKLState hLP b))
    (sourceTargetGroupIntoParent n a (hT a hak) p)
    (sourceTargetGroupIntoParent n b' (hT b' hbk) q') at hpB
  rwa [sourceIsParentMarkedPair_known hP b _ _ _ hPw hQw hpq] at hpB

#print axioms source_retained_parent_single_unmarked
#print axioms source_retained_parent_internal_unmarked
#print axioms source_retained_parent_earlier_degree
end
end QuantitativePratt
