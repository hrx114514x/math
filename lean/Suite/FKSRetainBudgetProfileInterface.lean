import Suite.FKSRetainBudgetTripleSums
import Suite.FKSGroupComponentResidualStats
import Suite.FKSGroupComponentResidual222

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

def RetainedStarCatalogue.rankProfileCounts
    {label : E → E ⊕ E} (B : RetainedStarCatalogue ed label) (cover : E → E)
    (f : E) (b : Finset E) : Prop :=
  let l := B.pivotLeafCount (fun _ => True) f
  let m := B.pivotLeafCount (fun e => (ed (cover e)).card < 5) f
  let q := B.pivotLeafCount (fun e => (ed (cover e)).card = 2) f
  let P := (b.filter (fun g => (ed g).card=2)).card
  m ≤ ∑ g ∈ b.filter (fun g => (ed g).card ≤ 4), (ed g).card ∧
    q ≤ 2*P ∧ q ≤ P+1 ∧
    l ≤ q + ∑ g ∈ b.filter (fun g => (ed g).card ≠ 2), (ed g).card ∧
    ((∀ g ∈ b, (ed g).card ≤ 4) → l=m)

theorem RetainedStarCatalogue.pair_profile_numeric_interface
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s)
    (c : E → Option V) (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e))
    (hmin : ∀ e, 2 ≤ (ed e).card) (hb : b.card = 2)
    (hcounts : ∀ f ∈ B.positivePivots (fun _ e => (ed (cover e)).card) t a,
      B.rankProfileCounts cover f b) :
    (∑ f ∈ a,B.pivotResidual (fun _ e => (ed (cover e)).card) t f) ≤ 1/24 := by
  classical
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  let P := B.positivePivots rank t a
  let l := B.pivotLeafCount (fun _ => True)
  let m := B.pivotLeafCount (fun e => (ed (cover e)).card<5)
  let q := B.pivotLeafCount (fun e => (ed (cover e)).card=2)
  let cost := B.pivotResidual rank t
  have hP (f : E) (hf : f ∈ P) : 0 < cost f := (Finset.mem_filter.mp hf).2
  have hstats (f : E) (hf : f ∈ P) := B.positive_pivot_residual_stats rank t f (hP f hf)
  have hcap := B.positive_pivots_integer_low_budget F L c cover hedge hh hs ht hli hc
  change (∑ f ∈ P,(m f-1 : ℕ)) ≤ _ at hcap
  obtain ⟨i,j,hij,hb⟩ := Finset.card_eq_two.mp hb
  have hL : (∑ g ∈ b.filter (fun g => (ed g).card ≤ 4), (ed g).card) =
      lowPairUnits (ed i).card (ed j).card := by rw [hb,exact_low_sum_pair i j (fun g => (ed g).card) hij]
  have hQ : (b.filter (fun g => (ed g).card=2)).card = pairTwoCount (ed i).card (ed j).card := by
    rw [hb,exact_two_filter_pair i j (fun g => (ed g).card) hij]
  have hOther : (∑ g ∈ b.filter (fun g => (ed g).card ≠ 2), (ed g).card) =
      pairOtherUnits (ed i).card (ed j).card := by
    rw [hb,exact_other_sum_pair i j (fun g => (ed g).card) hij]
  rw [hL] at hcap
  have Hnum (f : E) (hf : f ∈ P) := hcounts f hf
  have Hnum' (f : E) (hf : f ∈ P) :
      m f ≤ lowPairUnits (ed i).card (ed j).card ∧
      q f ≤ 2*pairTwoCount (ed i).card (ed j).card ∧
      q f ≤ pairTwoCount (ed i).card (ed j).card+1 ∧
      l f ≤ q f + pairOtherUnits (ed i).card (ed j).card := by
    have H := Hnum f hf
    unfold RetainedStarCatalogue.rankProfileCounts at H
    dsimp only at H
    rw [hL,hQ,hOther] at H
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩
  have hlow (H : (ed i).card ≤ 4 ∧ (ed j).card ≤ 4) (f : E) (hf : f ∈ P) : l f = m f := by
    apply (Hnum f hf).2.2.2.2
    intro g hg
    rw [hb] at hg
    rcases (by simpa using hg : g=i ∨ g=j) with rfl|rfl
    · exact H.1
    · exact H.2
  have HR := coverlist_pair_profile P l m q cost _ _ (hmin i) (hmin j)
    (fun f hf => ⟨(hstats f hf).1,(hstats f hf).2.1⟩) hP hcap Hnum' hlow
    (fun f hf => (hstats f hf).2.2.1)
    (fun f hf ht => ⟨((hstats f hf).2.2.2 ht).2,((hstats f hf).2.2.2 ht).1⟩)
  change (∑ f ∈ a,cost f) ≤ _
  rwa [B.sum_positive_pivots rank t a] at HR

theorem RetainedStarCatalogue.triple_profile_numeric_interface
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s)
    (c : E → Option V) (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e))
    (hmin : ∀ e, 2 ≤ (ed e).card) (hb : b.card = 3)
    (hcounts : ∀ f ∈ B.positivePivots (fun _ e => (ed (cover e)).card) t a,
      B.rankProfileCounts cover f b) :
    let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
    let res := ∑ f ∈ a, B.pivotResidual rank t f
    let six := ∃ f ∈ B.positivePivots rank t a, B.pivotLeafCount (fun _ => True) f = 6
    res ≤ 1/5 ∧ -1/400 ≤ sidePenaltyDeficit ed b res ∧
      TripleDeficitClassification ed b res six := by
  classical
  dsimp only
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  let P := B.positivePivots rank t a
  let l := B.pivotLeafCount (fun _ => True)
  let m := B.pivotLeafCount (fun e => (ed (cover e)).card<5)
  let q := B.pivotLeafCount (fun e => (ed (cover e)).card=2)
  let cost := B.pivotResidual rank t
  have hP (f : E) (hf : f ∈ P) : 0 < cost f := (Finset.mem_filter.mp hf).2
  have hstats (f : E) (hf : f ∈ P) := B.positive_pivot_residual_stats rank t f (hP f hf)
  have hcap := B.positive_pivots_integer_low_budget F L c cover hedge hh hs ht hli hc
  have hfee := B.pivotResidual_fee_bound F L c cover hedge hh hs ht hli hc
  have Hsum : (∑ f ∈ P,cost f) = ∑ f ∈ a,cost f := B.sum_positive_pivots rank t a
  change (∑ f ∈ P,(m f-1 : ℕ)) ≤ _ at hcap
  obtain ⟨i,j,k,hij,hik,hjk,Hb,Hor₁,Hor₂⟩ := three_ranks_sorted b (fun g => (ed g).card) hb
  have hL : (∑ g ∈ b.filter (fun g => (ed g).card ≤ 4), (ed g).card) =
      lowTripleUnits (ed i).card (ed j).card (ed k).card := by
    rw [Hb,exact_low_sum_three i j k (fun g => (ed g).card) hij hik hjk]
  have hQ : (b.filter (fun g => (ed g).card=2)).card =
      pairTwoCount (ed i).card (ed j).card + if (ed k).card=2 then 1 else 0 := by
    rw [Hb,exact_two_filter_three i j k (fun g => (ed g).card) hij hik hjk]
  have hOther : (∑ g ∈ b.filter (fun g => (ed g).card ≠ 2), (ed g).card) =
      tripleOtherUnits (ed i).card (ed j).card (ed k).card := by
    rw [Hb,exact_other_sum_three i j k (fun g => (ed g).card) hij hik hjk]
  rw [hL] at hcap
  have hF : (∑ f ∈ P,cost f) ≤
      componentSideFee (ed i).card+componentSideFee (ed j).card+componentSideFee (ed k).card := by
    rw [Hsum,← real_sum_three _ _ _ (fun g => componentSideFee (ed g).card) hij hik hjk,← Hb]
    exact hfee
  have Hnum (f : E) (hf : f ∈ P) := hcounts f hf
  have Hnum' (f : E) (hf : f ∈ P) :
      m f ≤ lowTripleUnits (ed i).card (ed j).card (ed k).card ∧
      q f ≤ 2*(pairTwoCount (ed i).card (ed j).card + if (ed k).card=2 then 1 else 0) ∧
      q f ≤ (pairTwoCount (ed i).card (ed j).card + if (ed k).card=2 then 1 else 0)+1 ∧
      l f ≤ q f+tripleOtherUnits (ed i).card (ed j).card (ed k).card := by
    have H := Hnum f hf
    unfold RetainedStarCatalogue.rankProfileCounts at H
    dsimp only at H
    rw [hL,hQ,hOther] at H
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩
  have hlow (H : (ed k).card ≤ 4) (f : E) (hf : f ∈ P) : l f = m f := by
    apply (Hnum f hf).2.2.2.2
    intro g hg
    rw [Hb] at hg
    rcases (by simpa using hg : g=i ∨ g=j ∨ g=k) with rfl|rfl|rfl
    · exact Hor₁.trans (Hor₂.trans H)
    · exact Hor₂.trans H
    · exact H
  have H222 (H : (ed k).card=2) : rankList222 ed b := by
    rw [Hb]
    exact rankList222_of_three ed i j k (by have HI := hmin i; omega)
      (by have HJ := hmin j; omega) H
  have h₂₂₂ (H : (ed k).card=2) : (∑ f ∈ P,cost f)=0 := by
    rw [Hsum]
    exact B.sum_pivotResidual_three_twos_zero F L c cover hedge hh hs ht hli
      (by omega) (H222 H) hc
  obtain ⟨Htot,HD,Hrare,Hneg⟩ := coverlist_triple_profile P l m q cost
    (ed i).card (ed j).card (ed k).card (hmin i) Hor₁ Hor₂
    (fun f hf => ⟨(hstats f hf).1,(hstats f hf).2.1⟩)
    hcap hF Hnum' hlow h₂₂₂ (fun f hf => (hstats f hf).2.2.1)
    (fun f hf ht => ((hstats f hf).2.2.2 ht).1)
  have HDdef : sidePenaltyDeficit ed b (∑ f ∈ a,cost f) =
      rankPenalty (ed i).card+rankPenalty (ed j).card+rankPenalty (ed k).card-∑ f ∈ P,cost f := by
    unfold sidePenaltyDeficit
    rw [Hsum,Hb,real_sum_three _ _ _ _ hij hik hjk]
  change (∑ f ∈ a,cost f) ≤ 1/5 ∧ -1/400 ≤ sidePenaltyDeficit ed b (∑ f ∈ a,cost f) ∧ _
  refine ⟨Hsum ▸ Htot,by rw [HDdef]; exact HD,?_⟩
  constructor
  · intro H
    rw [HDdef] at H
    obtain H | ⟨Hi,Hj,Hk,Hs⟩ := Hrare H
    · exact Or.inl (H222 H)
    · exact Or.inr ⟨Hb ▸ rankList223_of_three ed i j k Hi Hj Hk,Hs⟩
  · intro H
    rw [HDdef] at H
    obtain ⟨Hi,Hj,Hk,Hs⟩ := Hneg H
    exact ⟨Hb ▸ rankList223_of_three ed i j k Hi Hj Hk,Hs⟩

#print axioms RetainedStarCatalogue.pair_profile_numeric_interface
#print axioms RetainedStarCatalogue.triple_profile_numeric_interface
end
end FKS
