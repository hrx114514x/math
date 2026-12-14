import Suite.MatroidV22SparseResidualAtlas

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_parallel_retained_rank (r : Finset E→ℕ)
    (hm : ∀ ⦃S T⦄,S⊆T → r S≤r T)
    (hs : ∀ S T,r (S∪T)+r (S∩T)≤r S+r T)
    (P : Finset E) (a b : E) (ha : r {a}=1) (hb : r {b}=1)
    (hPar : r {a,b}≤1) (hA : finiteContractRank r P {a}=1) :
    finiteContractRank r P {b}=1 ∧ finiteContractRank r P {a,b}≤1 := by
  have hh := parallel_insert_rank_eq r hm hs a b ha hb hPar P
  have h' := parallel_insert_rank_eq r hm hs a b ha hb hPar (insert b P)
  rw [Finset.insert_eq_of_mem (Finset.mem_insert_self b P)] at h'
  have hA' : r (insert a P)-r P=1 := by
    rw [← hA]
    unfold finiteContractRank
    rw [show ({a}:Finset E)∪P=insert a P by ext e; simp]
  constructor
  · unfold finiteContractRank
    rw [show ({b}:Finset E)∪P=insert b P by ext e; simp,← hh,hA']
  · unfold finiteContractRank
    rw [show ({a,b}:Finset E)∪P=insert a (insert b P) by ext e; simp [or_assoc],
      h',← hh,hA']

/-- Every ordinary contact of a fully unblocked candidate has a genuine
matched residual slot, even if the contact is blocked in another color. -/
theorem sparse_ordinary_neighbor_projected_contact
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (a b : E) (hFree : ∀ c,finiteContractRank (r c) P {a}=1)
    (hCon : b∈sparseOrdinaryNeighbors part ordinary a) :
    ∃ c,finiteContractRank (r c) P {a}=1 ∧ finiteContractRank (r c) P {b}=1 ∧
      finiteContractRank (r c) P {a,b}≤1 := by
  rcases (sparse_mem_ordinary_neighbors part ordinary b a).mp hCon with hh|⟨c,hh,ho⟩
  · subst b
    let c := Classical.choice (inferInstance : Nonempty C)
    exact ⟨c,hFree c,hFree c,by simpa [hFree c]⟩
  · have hPart : ∀ e∈({a,b}:Finset E),part c e=part c a := by
      intro e he
      rcases Finset.mem_insert.mp he with he|he
      · simp [he]
      · rw [Finset.mem_singleton.mp he,hh]
    have hRank := (direct_sum_same_part_rank (part c) (fun b => loc (c,b))
      (r c) (hR c) (fun b => h0 (c,b)) _ (part c a) hPart).trans_le
      (hOrd c _ ho _ hPart)
    exact ⟨c,hFree c,sparse_parallel_retained_rank (r c) (hr.mono c)
      (hr.submod c) P a b (hr.singleton c a) (hr.singleton c b) hRank (hFree c)⟩

#print axioms sparse_parallel_retained_rank
#print axioms sparse_ordinary_neighbor_projected_contact
end
end MatroidBounds
