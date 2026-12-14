import Suite.FKSGroupGainLowerWithCover
import Suite.FKSGroupGainActualComponentData
import Suite.FKSGroupGainPivotResidual
import Suite.FKSGroupGainDirtyActualCost
import Suite.FKSSamplingCleanComponents

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- Fix data from the lower comparison's actual cover. Attach only the
pivots of the chosen component, and reuse its genuine ordinary and
pure residual costs in the upper comparison. -/
def gain_tested_clean_cost_row
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (keep : GainHighLabelType h τ → Prop) (cover : GainHighLabelType h τ → GainHighLabelType h τ)
    (hKeep : ∀ e,keep e → e.1∈T.active ∧ lowInterference ed h τ t e.1 ≤ σ*τ)
    (hPost : ∀ e : GainHighLabelType h τ,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u) ≤ (∑ u∈s,h u)+σ*τ)
    (hCover : ∀ e,B.isLeaf e → keep e → B.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e)  → 
      cover e∈gainHighProject (priceHigh h τ Finset.univ) t ∧ B.leaf e∈ed (cover e).1) :
    GainCleanCostRow C A T c where
  B := B
  J := B.gainComponentStars (gainHighProject (priceHigh h τ Finset.univ) a)
  keep := keep
  cover := cover
  pivots := by
    intro j hj
    obtain ⟨f,hf,hfEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
    exact ⟨f,(gainHighProject_mem _ _ f).mp hf,hfEq.symm⟩
  retained := hKeep
  post_test := fun _ _ e _ _ _=>hPost e
  chosen_cover := by
    intro e hL hK hA
    have H := hCover e hL hK hA
    exact ⟨(gainHighProject_mem _ _ (cover e)).mp H.1,H.2⟩

theorem gain_tested_clean_cost_row_residual
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (keep : GainHighLabelType h τ → Prop) (cover : GainHighLabelType h τ → GainHighLabelType h τ)
    (hKeep : ∀ e,keep e → e.1∈T.active ∧ lowInterference ed h τ t e.1 ≤ σ*τ)
    (hPost : ∀ e : GainHighLabelType h τ,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u) ≤ (∑ u∈s,h u)+σ*τ)
    (hCover : ∀ e,B.isLeaf e → keep e → B.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e)  → 
      cover e∈gainHighProject (priceHigh h τ Finset.univ) t ∧ B.leaf e∈ed (cover e).1) :
    let row := gain_tested_clean_cost_row C A T c B keep cover hKeep hPost hCover
    row.residual C A T c=
      ∑ f∈gainHighProject (priceHigh h τ Finset.univ) a,
        B.gainPivotResidual keep (gainHighProject (priceHigh h τ Finset.univ) t) cover f :=
  B.gain_component_stars_sum _ keep _ cover

theorem gain_low_cost_eq_interference (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s : Finset E) (e : E) :
    gainLowCost ed h (priceHigh h τ Finset.univ) s e=lowInterference ed h τ s e := by
  have H : s \ priceHigh h τ Finset.univ=priceLow h τ s := by
    ext z
    simp [priceHigh,priceLow,not_le]
  rw [gainLowCost,H]
  rfl

theorem gain_tested_clean_component (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (p : Finset E→ℝ) (Bad : Finset E→Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (hs : 0<p s) (ht : 0<p t) (hc : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hTest : SamplingTests ed h p Bad τ (σ*τ)) :
    let a := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    let b := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    GainCleanComponent ed h τ σ s t a b ∧
    (∀ e : GainHighLabelType h τ,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u) ≤ (∑ u∈s,h u)+σ*τ) ∧
    (∀ e : GainHighLabelType h τ,(∑ u∈insertionMove ed (samplingFlip ed h τ t b a) {e.1},h u) ≤ (∑ u∈t,h u)+σ*τ) := by
  intro a b
  obtain ⟨ha,hb,hR,hF⟩ := matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ t) C
  obtain ⟨hLow,hL,hR',hPost⟩ := clean_actual_component_conditions ed h τ σ p Bad s t C hs ht hc hTest
  have hd : ¬Bad s ∧ ¬Bad t := by
    constructor
    · intro H
      exact hc (Finset.mem_filter.mpr ⟨every_actual_component_is_listed ed _ _ C,Or.inl H⟩)
    · intro H
      exact hc (Finset.mem_filter.mpr ⟨every_actual_component_is_listed ed _ _ C,Or.inr (Or.inl H)⟩)
  exact ⟨⟨ha,hb,hF,hR,hLow,hL,hR'⟩,fun e=>hPost e.1 (Finset.mem_filter.mp e.2).2,fun e=>by
    have H := hTest.flipInsert t s ht hs hd.2 hd.1 _
      (every_actual_component_is_listed ed _ _ (swappedSamplingComponent ed _ _ C))
      e.1 (Finset.mem_filter.mp e.2).2
    unfold samplingComponentFlip at H
    rwa [swapped_sampling_component_left,swapped_sampling_component_right] at H⟩

#print axioms gain_tested_clean_cost_row_residual
end
end FKS
