import Suite.MatroidV10SparseInsertionDomains
import Suite.MatroidV22SparseOuterPressure

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C G : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C] [DecidableEq G]

/-- Literal §3 passing-mass accounting of the wider rainbow draft.
The tests use true global closures, not just a price comparison.
The ordinary anchor class and its unit capacity are supplied by the
rank-one summands. -/
theorem sparse_rainbow_passing_group_unique
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (S : Finset E) (Gset : Finset G) (A : G→Finset E)
    (hDis : Set.PairwiseDisjoint (↑Gset : Set G) A)
    (u : E→ℝ) (hu : ∀ a,0≤u a)
    (anchor : E→C) (sameSlot : C→E→Prop) (e : E)
    (hUnblocked : ∀ c T,T⊆Gset.biUnion A → (∀ a∈T,c≠anchor a) →
      rankLoad u T≤finiteContractRank (r c) S T)
    (hSingle : ∀ a∈Gset.biUnion A,∀ c,c≠anchor a → a∉actualRankClosure (r c) S)
    (hAnchorBlocked : ∀ a∈Gset.biUnion A,sameSlot (anchor a) a →
      e∈actualRankClosure (r (anchor a)) S)
    (hAnchorCap : ∀ c,rankLoad u ((Gset.biUnion A).filter (fun a => c=anchor a ∧ sameSlot c a))≤1)
    (k H : ℝ) (hK : (Fintype.card C:ℝ)=k) (hk : 0<k) (hH : H≤k/100)
    (hLarge : ∀ g∈Gset,k-4*H≤rankLoad u (A g)) :
    let pass (g : G) := (A g).filter (fun a => ∀ c,
      if c=anchor a then ¬sameSlot c a else a∉actualRankClosure (r c) (insert e S))
    (∑ g∈Gset,(rankLoad u (A g)-rankLoad u (pass g)))≤k ∧
    ((Gset.filter (fun g => rankLoad u (pass g)<k/4)).card≤1) := by
  classical
  dsimp only
  let T := Gset.biUnion A
  let bad (c : C) (a : E) := if c=anchor a then sameSlot c a else a∈actualRankClosure (r c) (insert e S)
  let W (c : C) := T.filter (bad c)
  have hRank (c : C) (h : e∈actualRankClosure (r c) S) :
      actualRankClosure (r c) (insert e S)=actualRankClosure (r c) S := by
    have he : r c (insert e S)=r c S := (Finset.mem_filter.mp h).2
    ext a
    simp only [actualRankClosure,Finset.mem_filter,Finset.mem_univ,true_and]
    have hh := rank_union_closure_eq (r c) (hr.mono c) (hr.submod c) S (insert e S) {a}
      (Finset.subset_insert _ _) he
    have hEq : S∪({a}:Finset E)=insert a S := by ext z; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [hEq,show insert e S∪({a}:Finset E)=insert a (insert e S) by ext z; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto] at hh
    rw [he,← hh]
  have hBudget (c : C) : rankLoad u (W c)≤1 := by
    by_cases h : e∈actualRankClosure (r c) S
    · apply le_trans _ (hAnchorCap c)
      apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hu a)
      intro a ha
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
      by_cases hc : c=anchor a
      · exact Finset.mem_filter.mpr ⟨ha,hc,by simpa [bad,hc] using hb⟩
      · have hC : a∈actualRankClosure (r c) S := by simpa only [bad,if_neg hc,hRank c h] using hb
        exact (hSingle a ha c hc hC).elim
    · have hNA (a : E) (ha : a∈W c) : c≠anchor a := by
        intro hh
        have hb := (Finset.mem_filter.mp ha).2
        have hc : sameSlot c a := by simpa [bad,hh] using hb
        exact h (hh.symm ▸ hAnchorBlocked a (Finset.mem_filter.mp ha).1 (hh ▸ hc))
      apply (hUnblocked c (W c) (Finset.filter_subset _ _) hNA).trans
      have hSub : W c∪S⊆actualRankClosure (r c) (insert e S) := by
        intro a ha
        rcases Finset.mem_union.mp ha with hA|hS
        · have hb := (Finset.mem_filter.mp hA).2
          simpa only [bad,if_neg (hNA a hA)] using hb
        · exact subset_actualRankClosure (r c) _ (Finset.mem_insert_of_mem hS)
      have hh := hr.mono c hSub
      rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c)] at hh
      have hs := hr.step c S e
      unfold finiteContractRank
      exact_mod_cast (show r c (W c∪S)-r c S≤1 by omega)
  let pass (g : G) := (A g).filter (fun a => ∀ c,
      if c=anchor a then ¬sameSlot c a else a∉actualRankClosure (r c) (insert e S))
  let lost (g : G) := A g \ pass g
  have hLoss (g : G) : rankLoad u (A g)-rankLoad u (pass g)=rankLoad u (lost g) := by
    have hsub : pass g⊆A g := Finset.filter_subset _ _
    have h := Finset.sum_sdiff (f := u) hsub
    change rankLoad u (lost g)+rankLoad u (pass g)=rankLoad u (A g) at h
    linarith only [h]
  have hD : Set.PairwiseDisjoint (↑Gset : Set G) lost := fun i hi j hj hij =>
    (hDis hi hj hij).mono Finset.sdiff_subset Finset.sdiff_subset
  have hSub : Gset.biUnion lost⊆(Finset.univ : Finset C).biUnion W := by
    intro a ha
    obtain ⟨g,hg,hag⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨ha,hNA⟩ := Finset.mem_sdiff.mp hag
    have hOne : ∃ c,bad c a := by
      apply Classical.byContradiction
      intro hn
      apply hNA
      apply Finset.mem_filter.mpr ⟨ha,?_⟩
      intro c
      have h := fun hc : bad c a => hn ⟨c,hc⟩
      by_cases hc : c=anchor a <;> simpa only [bad,hc,if_true,if_false] using h
    obtain ⟨c,hc⟩ := hOne
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨g,hg,ha⟩,hc⟩⟩
  have hTotal : (∑ g∈Gset,rankLoad u (lost g))≤k := by
    unfold rankLoad
    rw [← Finset.sum_biUnion hD]
    change rankLoad u (Gset.biUnion lost)≤k
    calc
      _ ≤ rankLoad u ((Finset.univ : Finset C).biUnion W) := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => hu a)
      _ ≤ ∑ c : C,rankLoad u (W c) := sparse_load_biUnion_le Finset.univ W u hu
      _ ≤ ∑ _c : C,(1:ℝ) := Finset.sum_le_sum (fun c _ => hBudget c)
      _ = k := by simpa using hK
  refine ⟨?_,?_⟩
  · change (∑ g∈Gset,(rankLoad u (A g)-rankLoad u (pass g)))≤k
    simp only [hLoss]
    exact hTotal
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hLi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hLj⟩ := Finset.mem_filter.mp hj
    apply Classical.byContradiction
    intro hne
    have hS : ({i,j}:Finset G)⊆Gset := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have h := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun g => rankLoad u (lost g)) hS
      (fun g _ _ => Finset.sum_nonneg (fun a _ => hu a))).trans hTotal
    rw [Finset.sum_insert (by simp [hne]),Finset.sum_singleton,← hLoss i,← hLoss j] at h
    change rankLoad u (pass i)<k/4 at hLi
    change rankLoad u (pass j)<k/4 at hLj
    linarith only [h,hLi,hLj,hLarge i hi,hLarge j hj,hH,hk]

#print axioms sparse_rainbow_passing_group_unique
end
end MatroidBounds
