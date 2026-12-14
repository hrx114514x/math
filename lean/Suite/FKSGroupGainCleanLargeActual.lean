import Suite.FKSGroupGainCleanForestActual
import Suite.FKSGroupGainSplitRemainder
import Suite.FKSGroupGainOrdinaryFeeBound

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- The exact data used to evaluate one orientation of a true graph
component, with its sampled cover and current tie choice. -/
structure GainCleanCostRow (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ) (c : E→Option V) where
  B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c)
  J : Finset {k // k∈B.stars}
  keep : GainHighLabelType h τ→Prop
  cover : GainHighLabelType h τ→GainHighLabelType h τ
  pivots : ∀ j∈J,∃ f : GainHighLabelType h τ,f.1∈a ∧ j.1=Sum.inl f
  retained : ∀ e,keep e→e.1∈T.active ∧ lowInterference ed h τ t e.1≤σ*τ
  post_test : ∀ j∈J,∀ e,B.isLeaf e → A.gainHighLabel c e=j.1 → keep e→
    (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u)≤(∑ u∈s,h u)+σ*τ
  chosen_cover : ∀ e,B.isLeaf e→keep e→B.creditData.active
    (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e) →
    (cover e).1∈t ∧ B.leaf e∈ed (cover e).1

def GainCleanCostRow.residual (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainCleanCostRow C A T c) : ℝ :=
    ∑ j∈K.J,K.B.gainLiveResidual K.keep (gainHighProject (priceHigh h τ Finset.univ) t) K.cover j

theorem gain_tagged_side_sum {M : Type} [AddCommMonoid M]
    (F G : E→M) (a b : Finset E) :
    (∑ x∈a.disjSum b,x.elim F G)=(∑ e∈a,F e)+(∑ e∈b,G e) := by
  rw [← Finset.map_inl_disjUnion_map_inr,Finset.sum_disjUnion]
  simp only [Finset.sum_map,Function.Embedding.inl_apply,Function.Embedding.inr_apply,Sum.elim_inl,Sum.elim_inr]

/-- Actual small-rank covering-list inequality on both orientations
certifies strict clean-component margin for cycles and large trees,
before averaging any tie choices or subtracting any reserve. -/
theorem GainCleanComponent.actual_large_component_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2 ≤ (ed e).card)
    (hshape : a.card+b.card ≤ (componentLinks ed a b).card ∨
      (a.card+b.card=(componentLinks ed a b).card+1 ∧
      (8≤a.card+b.card ∨ (a.card+b.card=7 ∧ ∃ e∈a∪b,3≤(ed e).card)))) :
    let ν := 2*((componentLinks ed a b).card:ℝ)-((a.card+b.card:ℕ):ℝ)
    ν/20000≤ν-((∑ e∈b,gainRobustOrdinary ed (A.kept c) e)+
      (∑ e∈a,gainRobustOrdinary ed (T.kept d) e)+K.residual C A T c+Q.residual C.symm T A d) := by
  classical
  dsimp only
  let R := K.residual C A T c+Q.residual C.symm T A d
  let ordinary (q : E⊕E) := q.elim (gainRobustOrdinary ed (T.kept d)) (gainRobustOrdinary ed (A.kept c))
  let ranks (q : E⊕E) := q.elim (fun e=>(ed e).card) (fun e=>(ed e).card)
  let W := a.disjSum b
  let l := (componentLinks ed a b).card
  have hrank (e : E⊕E) (_ : e∈W) : 2≤ranks e := by cases e <;> exact hmin _
  have hOrd (e : E⊕E) (_ : e∈W) : ordinary e ≤ 1/3+starSurcharge (ranks e:ℝ) := by
    cases e with
    | inl e =>
      change gainRobustOrdinary ed (T.kept d) e≤1/3+starSurcharge ((ed e).card:ℝ)
      unfold gainRobustOrdinary
      rw [linearSurcharge,star_card_surcharge ((by decide : 1≤2).trans (hmin e))]
      split
      · have H := star_surcharge_nonneg (show (1:ℝ)≤(ed e).card by exact_mod_cast ((by decide : 1≤2).trans (hmin e)))
        linarith only [H]
      · exact le_rfl
    | inr e =>
      change gainRobustOrdinary ed (A.kept c) e≤1/3+starSurcharge ((ed e).card:ℝ)
      unfold gainRobustOrdinary
      rw [linearSurcharge,star_card_surcharge ((by decide : 1≤2).trans (hmin e))]
      split
      · have H := star_surcharge_nonneg (show (1:ℝ)≤(ed e).card by exact_mod_cast ((by decide : 1≤2).trans (hmin e)))
        linarith only [H]
      · exact le_rfl
  have hR₁ := C.actual_catalogue_forest_fee A T c ht hli K.B K.J K.keep K.cover
    K.pivots K.retained K.post_test K.chosen_cover
  have hR₂ := C.symm.actual_catalogue_forest_fee T A d hs hli Q.B Q.J Q.keep Q.cover
    Q.pivots Q.retained Q.post_test Q.chosen_cover
  change K.residual C A T c≤_ at hR₁
  change Q.residual C.symm T A d≤_ at hR₂
  have hR : R≤∑ e∈W,componentSideFee (ranks e) := by
    have HE : (∑ e∈W,componentSideFee (ranks e))=
        (∑ e∈a,componentSideFee (ed e).card)+(∑ e∈b,componentSideFee (ed e).card) := by
      calc
        _ = ∑ e∈a.disjSum b,e.elim (fun e=>componentSideFee (ed e).card)
            (fun e=>componentSideFee (ed e).card) := by
          apply Finset.sum_congr rfl
          intro e _
          cases e <;> rfl
        _ = _ := gain_tagged_side_sum _ _ a b
    rw [HE]
    unfold R
    linarith only [hR₁,hR₂]
  have hForm : W.card≤l ∨ (W.card=l+1 ∧ (8≤W.card ∨ (W.card=7 ∧ ∃ z∈W,3≤ranks z))) := by
    dsimp only [W]
    rw [Finset.card_disjSum]
    rcases hshape with H|⟨H,H'|⟨H',e,he,heR⟩⟩
    · exact Or.inl H
    · exact Or.inr ⟨H,Or.inl H'⟩
    · refine Or.inr ⟨H,Or.inr ⟨H',?_⟩⟩
      rcases Finset.mem_union.mp he with HE|HE
      · exact ⟨Sum.inl e,Finset.inl_mem_disjSum.mpr HE,heR⟩
      · exact ⟨Sum.inr e,Finset.inr_mem_disjSum.mpr HE,heR⟩
  have HG := gain_large_component_margin W ranks ordinary R l hrank hOrd hR hForm
  dsimp only at HG
  change _≤_-( (∑ e∈a.disjSum b,e.elim (gainRobustOrdinary ed (T.kept d))
    (gainRobustOrdinary ed (A.kept c)))+ R) at HG
  rw [gain_tagged_side_sum] at HG
  have HW : W.card=a.card+b.card := Finset.card_disjSum a b
  rw [HW] at HG
  unfold R l at HG
  linarith only [HG]

#print axioms GainCleanComponent.actual_large_component_margin
end
end FKS
