import Suite.MatroidV22SparseLiteralTransfer
import Suite.MatroidV10SimplePivot

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

theorem sparse_contract_independent_union
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (P L : Finset E) (hP : ∀ c,R c P=P.card)
    (hL : ∀ c,finiteContractRank (R c) P L=L.card) :
    Disjoint P L ∧ ∀ c,R c (P∪L)=(P∪L).card := by
  have hRank (c : C) : R c (L∪P)=L.card+P.card := by
    have hh := hL c
    change R c (L∪P)-R c P=L.card at hh
    have hM := hr.mono c (Finset.subset_union_right : P⊆L∪P)
    rw [hP c] at hh hM
    omega
  let c := Classical.choice (inferInstance : Nonempty C)
  have hC := hr.cardLe c (L∪P)
  rw [hRank c] at hC
  have hI := Finset.card_union_add_card_inter L P
  have hZ : (L∩P).card=0 := by omega
  have hD : Disjoint L P := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hZ)
  refine ⟨hD.symm,fun c => ?_⟩
  rw [Finset.union_comm P L,hRank c,Finset.card_union_of_disjoint hD]

/-- Release a client blocked only in the ordinary summand of one pivot.
The actual rank-one summand contains no other selected element. -/
theorem sparse_remove_private_ordinary_pivot
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,R c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (hP : ∀ c,R c P=P.card) (f e : E) (hf : f∈P)
    (i : C) (hPart : part i e=part i f) (ho : ordinary (i,part i e))
    (hOthers : ∀ c,c≠i → finiteContractRank (R c) P {e}=1) :
    ∀ c,finiteContractRank (R c) (P.erase f) {e}=1 := by
  classical
  intro c
  have hUp (c : C) : finiteContractRank (R c) (P.erase f) {e}≤1 := by
    unfold finiteContractRank
    rw [show ({e}:Finset E)∪P.erase f=insert e (P.erase f) by ext x; simp]
    have hh := hr.step c (P.erase f) e
    omega
  by_cases hc : c=i
  · subst c
    let b := part i e
    let J := P.erase f
    have hfB : part i f=b := hPart.symm
    have hSame : J.filter (fun a => part i a=b)=∅ := by
      ext a
      simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
      rintro ⟨ha,he⟩
      have hAf : a≠f := (Finset.mem_erase.mp ha).1
      have hAP : a∈P := Finset.mem_of_mem_erase ha
      have hP' : ({a,f}:Finset E)⊆P :=
        Finset.insert_subset hAP (Finset.singleton_subset_iff.mpr hf)
      have hRank := independent_rank_subsets (R i) (hr.cardLe i) (hr.step i) P {a,f} hP' (hP i)
      have hC : ({a,f}:Finset E).card=2 := by simp [hAf]
      have hSet : ∀ x∈({a,f}:Finset E),part i x=b := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hx|hx
        · simpa [hx] using he
        · simpa [Finset.mem_singleton.mp hx] using hfB
      have hR' := direct_sum_same_part_rank (part i) (fun b => loc (i,b))
        (R i) (hR i) (fun b => h0 (i,b)) {a,f} b hSet
      have hOrd' := hOrd i b ho {a,f} hSet
      rw [hR',hC] at hRank
      exact (by omega : ¬(2:ℕ)≤1) (hRank ▸ hOrd')
    have hEl : loc (i,b) {e}=1 := by
      rw [← direct_sum_same_part_rank (part i) (fun b => loc (i,b))
        (R i) (hR i) (fun b => h0 (i,b)) {e} b (by intro a ha; simp [Finset.mem_singleton.mp ha,b])]
      exact hr.singleton i e
    have hN : R i (insert e J)≠R i J := by
      intro hh
      rw [hR i,hR i,direct_sum_insert_rank_eq_iff] at hh
      change loc (i,b) (insert e (J.filter (fun a => part i a=b)))=
        loc (i,b) (J.filter (fun a => part i a=b)) at hh
      rw [hSame,show insert e (∅:Finset E)={e} by simp,hEl,h0] at hh
      contradiction
    have hM : R i J≤R i (insert e J) := hr.mono i (Finset.subset_insert e J)
    have hS : R i (insert e J)≤R i J+1 := hr.step i J e
    change R i (({e}:Finset E)∪J)-R i J=1
    rw [show ({e}:Finset E)∪J=insert e J by ext x; simp]
    omega
  · have hh := finite_contract_rank_antitone (R c) (hr.mono c) (hr.submod c)
      (P.erase f) P (Finset.erase_subset _ _) ({e}:Finset E)
    rw [hOthers c hc] at hh
    exact le_antisymm (hUp c) hh

#print axioms sparse_contract_independent_union
#print axioms sparse_remove_private_ordinary_pivot
end
end MatroidBounds
