import Suite.FKSGroupGainDirtyGraph
import Suite.FKSGroupGainPivotResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

theorem gain_projected_pivot_fee_unit
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (keep : GainHighLabelType h τ→Prop) (cover : GainHighLabelType h τ→GainHighLabelType h τ)
    (R : E→Prop) (f : GainHighLabelType h τ) (hRank : 2≤(ed f.1).card) :
    let r := B.gainPivotResidual keep (gainHighProject (priceHigh h τ Finset.univ) t) cover f
    gainRobustOrdinary ed R f.1+r≤1 ∧
      (3≤(ed f.1).card → gainRobustOrdinary ed R f.1+r≤20/21) := by
  dsimp only
  apply gain_dirty_vertex_cost_caps ed _ f.1 _ hRank
  unfold RetainedStarCatalogue.gainPivotResidual
  split
  · exact B.gainLiveResidual_unit_third keep _ cover _
  · norm_num

theorem gain_projected_pivot_nonleaf_two_fee
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (keep : GainHighLabelType h τ→Prop) (cover : GainHighLabelType h τ→GainHighLabelType h τ)
    (R : E→Prop) (f : GainHighLabelType h τ) (hRank : (ed f.1).card=2) (ht : Matching ed t)
    (hDegree : 2≤(blockers ed (priceHigh h τ t) f.1).card) (hi : Function.Injective ed) :
    gainRobustOrdinary ed R f.1+
      B.gainPivotResidual keep (gainHighProject (priceHigh h τ Finset.univ) t) cover f≤2/3 := by
  have H := gain_ordinary_robust_le_two_thirds ed R f.1 hRank.ge
  unfold RetainedStarCatalogue.gainPivotResidual
  split
  · rename_i hF
    rw [gain_dirty_rank_two_nonleaf_residual_zero A c B f hF keep cover ht hRank hDegree hi,add_zero]
    exact H
  · simpa using H

#print axioms gain_projected_pivot_fee_unit
#print axioms gain_projected_pivot_nonleaf_two_fee
end
end FKS
