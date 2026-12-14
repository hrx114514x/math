import Suite.FKSGroupGainLowerWithCover
import Suite.FKSGroupGainActualComponentData
import Suite.FKSGroupGainPivotResidual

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
def gain_actual_clean_cost_row
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (keep : GainHighLabelType h τ → Prop) (cover : GainHighLabelType h τ → GainHighLabelType h τ)
    (hKeep : ∀ e,keep e → e.1∈T.active ∧ lowInterference ed h τ t e.1 ≤ σ*τ)
    (hPost : ∀ e,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u) ≤ (∑ u∈s,h u)+σ*τ)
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
  post_test := fun _ _ e _ _ _=>hPost e.1
  chosen_cover := by
    intro e hL hK hA
    have H := hCover e hL hK hA
    exact ⟨(gainHighProject_mem _ _ (cover e)).mp H.1,H.2⟩

theorem gain_actual_clean_cost_row_residual
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (keep : GainHighLabelType h τ → Prop) (cover : GainHighLabelType h τ → GainHighLabelType h τ)
    (hKeep : ∀ e,keep e → e.1∈T.active ∧ lowInterference ed h τ t e.1 ≤ σ*τ)
    (hPost : ∀ e,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u) ≤ (∑ u∈s,h u)+σ*τ)
    (hCover : ∀ e,B.isLeaf e → keep e → B.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e)  → 
      cover e∈gainHighProject (priceHigh h τ Finset.univ) t ∧ B.leaf e∈ed (cover e).1) :
    let row := gain_actual_clean_cost_row C A T c B keep cover hKeep hPost hCover
    row.residual C A T c=
      ∑ f∈gainHighProject (priceHigh h τ Finset.univ) a,
        B.gainPivotResidual keep (gainHighProject (priceHigh h τ Finset.univ) t) cover f :=
  B.gain_component_stars_sum _ keep _ cover

#print axioms gain_actual_clean_cost_row_residual
end
end FKS
