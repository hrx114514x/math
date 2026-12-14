import Suite.FKSGroupGainCleanTwoActual
import Suite.FKSGroupGainSingleCoverFee
import Suite.FKSGroupGainPairActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1650000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanComponent.singleton_center_strict
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (g : E)
    (hb : b={g}) (hForwardUnion : b.biUnion (blockers ed (priceHigh h τ s))=a)
    (hU : A.usable g) : A.isStrict g := by
  have HW := (clean_flip_price_balance ed h τ σ s t a b A.inhabitedEdges A.price_nonneg
    C.left C.right C.forwardClosed C.backwardClosed C.clean C.forwardTest C.backwardTest).2
  rw [hb,Finset.singleton_biUnion] at hForwardUnion
  rw [hb,Finset.sum_singleton,←hForwardUnion] at HW
  exact A.gain_clean_star_center_strict g hU HW

/-- Actual two/one-sided clean tree bound with literal uniform means
for its two vertices and literal pure residuals on both sides. -/
theorem GainCleanComponent.two_one_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2≤(ed e).card) (ha2 : a.card=2) (hb1 : b.card=1)
    (hTree : (componentLinks ed a b).card=b.card+1)
    (hForwardUnion : b.biUnion (blockers ed (priceHigh h τ s))=a)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hU : ∀ e∈a,T.usable e) (hUb : ∀ e∈b,A.usable e)
    (hWindow : ∀ e∈a,T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ)) :
    (∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d≤13/14+1/24 := by
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hb1
  have HG : g∈b := by rw [hg]; simp
  have HCenter := C.singleton_center_strict A g hg hForwardUnion (hUb g HG)
  have HB : (∑ e∈b,A.gainMeanOrdinary e)=0 := by
    rw [hg,Finset.sum_singleton,A.gain_mean_ordinary_strict g HCenter]
  have HA := C.two_side_ordinary A T ha2 hTree hReverseUnion hU hWindow (fun e _=>hmin e)
  have HK := K.actual_single_cover_zero C A T c ht hb1
  have HQ := Q.actual_pair_fee C.symm T A d hs hli ha2 (fun e _=>hmin e)
  linarith only [HA,HB,HK,HQ]

/-- Actual four-vertex clean path: two true size-two sides give the
sum of the rigorous two-link bounds. -/
theorem GainCleanComponent.two_two_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2≤(ed e).card) (ha2 : a.card=2) (hb2 : b.card=2)
    (hTree : (componentLinks ed a b).card=3)
    (hForwardUnion : b.biUnion (blockers ed (priceHigh h τ s))=a)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hU : ∀ e∈a,T.usable e) (hUb : ∀ e∈b,A.usable e)
    (hWindow : ∀ e∈a,T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (hWindow' : ∀ e∈b,A.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ)) :
    (∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d≤2*(13/14+1/24) := by
  have HA := C.two_side_ordinary A T ha2 (by rw [hb2,hTree]) hReverseUnion hU hWindow (fun e _=>hmin e)
  have HB := C.symm.two_side_ordinary T A hb2 (by rw [ha2,componentLinks_card_swap,hTree])
    hForwardUnion hUb hWindow' (fun e _=>hmin e)
  have HK := K.actual_pair_fee C A T c ht hli hb2 (fun e _=>hmin e)
  have HQ := Q.actual_pair_fee C.symm T A d hs hli ha2 (fun e _=>hmin e)
  linarith only [HA,HB,HK,HQ]

#print axioms GainCleanComponent.two_one_margin
#print axioms GainCleanComponent.two_two_margin
end
end FKS
