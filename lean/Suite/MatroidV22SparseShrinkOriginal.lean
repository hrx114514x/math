import Suite.MatroidV22SparseShrinkSummands
import Suite.MatroidV22SparsePrivatePivotRelease

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B]

/-- On a trace carried in a single component the contracted global rank
is exactly the contracted local rank of that component. -/
theorem sparse_contracted_trace_rank
    (part : C→E→B) (loc : C×B→Finset E→ℕ) (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (P : Finset E) (c : C) (b : B) (T : Finset E) (hT : ∀ e∈T,part c e=b) :
    finiteContractRank (R c) P T =
    finiteContractRank (loc (c,b)) (P.filter (fun e => part c e=b)) T := by
  classical
  rw [sparse_contract_direct_sum_exact part loc R hR hm P c T,Finset.sum_eq_single b]
  · rw [Finset.filter_eq_self.mpr hT]
  · intro j _ hj
    have hE : T.filter (fun e => part c e=j)=∅ := by
      ext e
      simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
      exact fun h => hj (h.2.symm.trans (hT e h.1))
    simp [hE,finiteContractRank]
  · simp

theorem sparse_contract_singleton_free_iff
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R) (c : C) (P : Finset E) (a : E) :
    finiteContractRank (R c) P {a}=1 ↔ R c (insert a P)≠R c P := by
  unfold finiteContractRank
  rw [show ({a}:Finset E)∪P=insert a P by ext e; simp]
  have hM := hr.mono c (Finset.subset_insert a P)
  have hS := hr.step c P a
  omega

/-- Literal source shrink-monotonicity with a single feasible vector:
all labels unblocked in exceptional colors preserve their old weights,
even when an ordinary color had blocked that label. -/
theorem sparse_literal_shrink_residual
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (P J : Finset E) (hJ : J⊆P)
    (x z : E→ℝ) (hx : ∀ e,0≤x e) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (hX : ∀ c T,rankLoad x T≤R c T)
    (hOld : ∀ c S,(∀ e∈S,finiteContractRank (R c) P {e}=1) →
      rankLoad z S≤finiteContractRank (R c) P S) :
    let dom (p : C×B) := Finset.univ.filter (fun e => part p.1 e=p.2)
    let pick (p : C×B) := J.filter (fun e => part p.1 e=p.2)
    let Cl (p : C×B) := actualRankClosure (loc p) (pick p)∩dom p
    ∃ z', (∀ e,0≤z' e ∧ z' e≤x e) ∧
      (∀ e,(∀ c,1<loc (c,part c e) (dom (c,part c e)) → finiteContractRank (R c) P {e}=1) →
        z e≤z' e) ∧
      (∀ c S,(∀ e∈S,finiteContractRank (R c) J {e}=1) →
        rankLoad z' S≤finiteContractRank (R c) J S) ∧
      rankLoad x Finset.univ-rankLoad z' Finset.univ≤
        ∑ p∈(Finset.univ : Finset (C×B)).filter (fun p => 1<loc p (dom p)),
          ((loc p (pick p):ℝ)-rankLoad x (Cl p)) := by
  classical
  dsimp only
  let dom (p : C×B) := (Finset.univ : Finset E).filter (fun e => part p.1 e=p.2)
  let pick (P : Finset E) (p : C×B) := P.filter (fun e => part p.1 e=p.2)
  have hLocPick (P : Finset E) (p : C×B) : pick P p⊆dom p := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have hLocalFeas (p : C×B) (T : Finset E) (hT : T⊆dom p) : rankLoad x T≤loc p T := by
    have he := direct_sum_same_part_rank (part p.1) (fun b => loc (p.1,b))
      (R p.1) (hR p.1) (fun b => h0 (p.1,b)) T p.2
      (fun e he => (Finset.mem_filter.mp (hT he)).2)
    change R p.1 T=loc p T at he
    rw [← he]
    exact hX p.1 T
  have hEqu (P : Finset E) (p : C×B) (e : E) (he : e∈dom p) :
      e∉actualRankClosure (loc p) (pick P p) ∩ dom p ↔ finiteContractRank (R p.1) P {e}=1 := by
    have hR' := sparse_contracted_trace_rank part loc R hR hm P p.1 p.2 {e}
      (fun a ha => Finset.mem_singleton.mp ha ▸ (Finset.mem_filter.mp he).2)
    rw [hR']
    change e∉actualRankClosure (loc p) (pick P p) ∩ dom p ↔
      loc p (({e}:Finset E)∪pick P p)-loc p (pick P p)=1
    rw [show ({e}:Finset E)∪pick P p=insert e (pick P p) by ext a; simp]
    have hM := hm p (Finset.subset_insert e (pick P p))
    have hS := hs p ({e}:Finset E) (pick P p)
    rw [show ({e}:Finset E)∪pick P p=insert e (pick P p) by ext a; simp] at hS
    have hS1 : loc p {e}=1 := by
      have hh := direct_sum_same_part_rank (part p.1) (fun b => loc (p.1,b))
        (R p.1) (hR p.1) (fun b => h0 (p.1,b)) {e} p.2
        (fun a ha => Finset.mem_singleton.mp ha ▸ (Finset.mem_filter.mp he).2)
      rw [hr.singleton] at hh
      exact hh.symm
    rw [hS1] at hS
    simp only [actualRankClosure,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,he,and_true]
    change ¬loc p (insert e (pick P p))=loc p (pick P p) ↔ _
    omega
  have hLocalOld (p : C×B) (_ : p∈(Finset.univ : Finset (C×B))) (T : Finset E)
      (hT : T⊆dom p) (hD : Disjoint T (actualRankClosure (loc p) (pick P p)∩dom p)) :
      rankLoad z T≤finiteContractRank (loc p) (pick P p) T := by
    have hF (e : E) (he : e∈T) : finiteContractRank (R p.1) P {e}=1 :=
      (hEqu P p e (hT he)).mp (fun h => Finset.disjoint_left.mp hD he h)
    have hR' := sparse_contracted_trace_rank part loc R hR hm P p.1 p.2 T
      (fun e he => (Finset.mem_filter.mp (hT he)).2)
    exact hR' ▸ hOld p.1 T hF
  obtain ⟨z',hz',hKeep,hNew,hLoss⟩ := sparse_exceptional_summands_shrink_preserving
    (Finset.univ : Finset (C×B)) dom (pick P) (pick J) loc (hLocPick P)
    (fun p => Finset.filter_subset_filter _ hJ) (hLocPick J) hm hs
    x z hx hz hLocalOld hLocalFeas
  refine ⟨z',hz',?_,?_,hLoss⟩
  · intro e he
    apply hKeep e
    intro p _ hp hB
    have heD := (Finset.mem_inter.mp hB).2
    have hPart : part p.1 e=p.2 := (Finset.mem_filter.mp heD).2
    have he' : finiteContractRank (R p.1) P {e}=1 := he p.1 (by simpa [hPart] using hp)
    exact ((hEqu P p e heD).mpr he') hB
  · intro c T hT
    rw [sparse_contract_direct_sum_exact part loc R hR hm J c T,
      ← sparse_direct_volume_partition (part c) z' T,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro b _
    let U := T.filter (fun e => part c e=b)
    change rankLoad z' U≤finiteContractRank (loc (c,b)) (pick J (c,b)) U
    have hSub (e : E) (he : e∈U) : e∈dom (c,b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
    exact hNew (c,b) (Finset.mem_univ _) U hSub (Finset.disjoint_left.mpr (fun e he =>
      (hEqu J (c,b) e (hSub e he)).mpr (hT e (Finset.mem_filter.mp he).1)))

#print axioms sparse_contracted_trace_rank
#print axioms sparse_contract_singleton_free_iff
#print axioms sparse_literal_shrink_residual
end
end MatroidBounds
