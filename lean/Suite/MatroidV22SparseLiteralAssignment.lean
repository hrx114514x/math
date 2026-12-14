import Suite.MatroidV22SparseLiteralInsertion
import Suite.MatroidV10SparseAssignmentLogic
import Suite.MatroidV22SparseOriginalPrescribedClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact Sparse §4 assignment, literal maximum-price ranks and actual
ordinary contacts. This calls the arbitrary-group Lean insertion lemma. -/
theorem sparse_literal_assignment_outside_closure
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (S P : Finset E) (hPS : P⊆S)
    (hP : ∀ c,R c P=P.card)
    (A : E→Finset E) (hDis : Set.PairwiseDisjoint (↑(S\P) : Set E) A)
    (q : E→ℝ) (hq : ∀ e,0<q e)
    (hPrice : ∀ g∈S\P,∀ a∈A g,q a=q g)
    (hOpt : ∀ T,(∀ c,R c T=T.card) → rankLoad q T≤rankLoad q S)
    (z : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤1) (hzOrig : ∀ c S,rankLoad z S≤R c S)
    (hzP : ∀ c T,T⊆(S\P).biUnion A → rankLoad z T≤finiteContractRank (R c) P T)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hExc : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
    (hMass : ∀ g∈S\P,k-8*(k/1000)≤rankLoad z (A g))
    (hNear : ∀ g∈S\P,∀ a∈A g,k-9*(k/1000)≤
      rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)) :
    let out := (Finset.univ : Finset E).filter (fun e => ∀ c,finiteContractRank (R c) P {e}=1)
    let contact (g e : E) := rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A g)
    ∃ assign : E→Option E,
      (∀ e∈out,∃ g∈S\P,assign e=some g ∧ 3*k/5<contact g e ∧ q e≤q g) ∧
      (∀ g∈S\P,∀ a∈A g, a∈out → assign a=some g) ∧
      (∀ e∈out,∀ f∈out,∀ g,e≠f →
        (∀ c,finiteContractRank (R c) P {e,f}=2) →
        assign e=some g → assign f=some g → q e+q f≤q g) := by
  classical
  let Gset := S\P
  let out := (Finset.univ : Finset E).filter (fun e => ∀ c,finiteContractRank (R c) P {e}=1)
  let U := Finset.univ\out
  let contact (g e : E) := rankLoad z (sparseOrdinaryNeighbors part ordinary e∩A g)
  let eli (L : Finset E) := Disjoint P L ∧ ∀ c,R c (P∪L)=(P∪L).card
  have hAll (e : E) : (∑ g∈Gset,contact g e)≤k := by
    let W (g : E) := sparseOrdinaryNeighbors part ordinary e∩A g
    have hD : Set.PairwiseDisjoint (↑Gset : Set E) W := by
      intro g hg j hj hne
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hDis hg hj hne))
    change (∑ g∈Gset,rankLoad z (W g))≤k
    unfold rankLoad
    rw [← Finset.sum_biUnion hD]
    have hSub : Gset.biUnion W⊆sparseOrdinaryNeighbors part ordinary e :=
      Finset.biUnion_subset.mpr (fun i _ => Finset.inter_subset_left)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => (hz a).1)).trans
      ((sparse_ordinary_contact_cap part ordinary loc R hr hR h0 hOrd
        z (fun a => (hz a).1) hzOrig e).trans_eq hK)
  have hEligible (L : Finset E) (hL : ∀ c,finiteContractRank (R c) P L=L.card) : eli L := by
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
  have hSolo (e : E) (he : e∉U) : eli {e} := by
    apply hEligible
    have hh : e∈out := Classical.byContradiction (fun h => he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
    exact fun c => by simpa using (Finset.mem_filter.mp hh).2 c
  have hInsert (L G' : Finset E) (hTwo : L.card≤2) (hE : eli L) (hG : G'⊆Gset)
      (hBud : ∀ g∈G',(∑ e∈L,contact g e)≤4*k/5) :
      (∑ e∈L,q e)+(∑ g∈G',q g)≤∑ g∈Gset,q g := by
    have hDis' : Set.PairwiseDisjoint (↑G' : Set E) A :=
      fun g hg j hj hn => hDis (hG hg) (hG hj) hn
    have hGA : G'.biUnion A⊆Gset.biUnion A := Finset.biUnion_subset.mpr
      (fun j hj => Finset.subset_biUnion_of_mem _ (hG hj))
    obtain ⟨T,hT,hTD,hTI,hTN⟩ := sparse_literal_two_prescribed_insertion
      R hr part loc hR h0 hm hs hc ordinary hOrd G' A hDis' P P L Finset.Subset.rfl hTwo
      hE.2 z hz hzOrig (fun c T hT => hzP c T (hT.trans hGA)) k hk hK (fun a _ => hExc a)
      (fun g hg => hMass g (hG hg)) (fun g hg => hNear g (hG hg)) hBud
    have hTQ := private_price_of_exact_representatives G' A hDis' q q
      (fun g hg => hPrice g (hG hg)) T hT hTN
    have hQ := hOpt _ hTI
    unfold rankLoad at hQ hTQ
    rw [Finset.sum_union hTD,Finset.sum_union hE.1,hTQ,← Finset.sum_sdiff (f := q) hPS] at hQ
    linarith only [hQ]
  obtain ⟨assign,hA,hPair⟩ := sparse_assignment_from_representative_insertion
    Gset U k (by linarith) q hq q contact (fun _ _ => Finset.sum_nonneg (fun e _ => (hz e).1))
    hAll eli hSolo hInsert
  have hNU (e : E) (he : e∈out) : e∉U := fun h => (Finset.mem_sdiff.mp h).2 he
  refine ⟨assign,fun e he => hA e (hNU e he),?_,?_⟩
  · intro g hg a ha hao
    obtain ⟨j,hj,hjA,hjC,_⟩ := hA a (hNU a hao)
    by_cases h : j=g
    · simpa [h] using hjA
    · have hh : ({j,g}:Finset E)⊆Gset :=
        Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hg)
      have hs := (Finset.sum_le_sum_of_subset_of_nonneg hh
        (fun i _ _ => Finset.sum_nonneg (fun e _ => (hz e).1))).trans (hAll a)
      rw [Finset.sum_insert (by simp [h]),Finset.sum_singleton] at hs
      change contact j a+contact g a≤k at hs
      have hNear' : k-9*(k/1000)≤contact g a := hNear g hg a ha
      exfalso
      linarith only [hs,hjC,hNear',hk]
  · intro e he f hf g hef hCompat heA hfA
    have hC : ({e,f}:Finset E).card=2 := by simp [hef]
    have hE := hEligible {e,f} (fun c => (hCompat c).trans hC.symm)
    exact hPair e f g (hNU e he) (hNU f hf) hef hE heA hfA

#print axioms sparse_literal_assignment_outside_closure
end
end MatroidBounds
