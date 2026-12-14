import Suite.FKSGroupGainSixActualTerminal
import Suite.FKSGroupGainSmallTreeActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- Actual nonstar five-vertex tree: a two-side leaves its 13/14
ordinary and 1/24 residual bounds, and the triple loses less
than 1/400 against the exact ordinary baseline. -/
theorem GainCleanComponent.two_three_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2 ≤ (ed e).card) (ha2 : a.card=2) (hb3 : b.card=3)
    (hTree : (componentLinks ed a b).card=b.card+1)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hU : ∀ e∈a,T.usable e)
    (hWindow : ∀ e∈a,T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ)) :
    (∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d ≤ 13/14+1/24+2+1/400 := by
  have HA := C.two_side_ordinary A T ha2 hTree hReverseUnion hU hWindow (fun e _=>hmin e)
  have HQ := Q.actual_pair_fee C.symm T A d hs hli ha2 (fun e _=>hmin e)
  have HK := (K.actual_triple_fee C A T c ht hli hb3 (fun e _=>hmin e)).2.1
  have HB := A.gain_side_ordinary_saving b (fun e _=>hmin e)
  rw [side_base_sum_three ed b hb3] at HB
  norm_num at HK ⊢
  linarith only [HA,HB,HK,HQ]

#print axioms GainCleanComponent.two_three_margin
end
end FKS
