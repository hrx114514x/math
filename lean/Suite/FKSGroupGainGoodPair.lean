import Suite.FKSGroupGainComponentUpper
import Suite.FKSGroupGainPairLedger
import Suite.FKSGroupGainPairTieCombine

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3400000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_tested_good_pair (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (p : Finset E→ℝ) (bad : Finset (Finset E)) (s t : Finset E)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (hA : A.active=priceHigh h τ Finset.univ) (hT : T.active=priceHigh h τ Finset.univ)
    (K : ∀ c,GainDirtyCostRow A c) (Q : ∀ d,GainDirtyCostRow T d)
    (F G DF DG : (E→Option V)→ℝ)
    (hF : ∀ c,F c =
      (∑ e : ↥(priceHigh h τ t),gainRobustOrdinary ed (A.kept c) e.1)+
      (∑ e : ↥(priceHigh h τ s),(K c).pivotFee A c t (gainHighLabelOfCut h τ s e))+DF c)
    (hG : ∀ d,G d =
      (∑ e : ↥(priceHigh h τ s),gainRobustOrdinary ed (T.kept d) e.1)+
      (∑ e : ↥(priceHigh h τ t),(Q d).pivotFee T d s (gainHighLabelOfCut h τ t e))+DG d)
    (hDF : ∀ c,DF c≤gainRowDeletionEnvelope ed h τ σ p t)
    (hDG : ∀ d,DG d≤gainRowDeletionEnvelope ed h τ σ p s)
    (hTest : SamplingTests ed h p (fun m=>m∈bad) τ (σ*τ))
    (hs : 0<p s) (ht : 0<p t) (hS : Matching ed s) (hM : Matching ed t)
    (hi : Function.Injective ed)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2≤(ed e).card)
    (hKeepK : ∀ c e,(K c).keep e → lowInterference ed h τ t e.1≤σ*τ)
    (hKeepQ : ∀ d e,(Q d).keep e → lowInterference ed h τ s e.1≤σ*τ)
    (hCovK : ∀ c e,(K c).cat.isLeaf e → (K c).keep e → (K c).cat.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e) →
      (K c).cover e∈gainHighProject (priceHigh h τ Finset.univ) t ∧ (K c).cat.leaf e∈ed ((K c).cover e).1)
    (hCovQ : ∀ d e,(Q d).cat.isLeaf e → (Q d).keep e → (Q d).cat.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) s) (T.gainHighLabel d e) →
      (Q d).cover e∈gainHighProject (priceHigh h τ Finset.univ) s ∧ (Q d).cat.leaf e∈ed ((Q d).cover e).1)
    (hℓ : ℓ∈samplingToleranceInterval)
    (off : highComponentVertex h τ s t→ℝ)
    (hOff : off=fun z=>z.elim (fun f=>T.offset f.1) (fun f=>A.offset f.1)) :
    let a := priceHigh h τ s
    let b := priceHigh h τ t
    let R := ∑ C∈listedMatchingComponents ed a b,gainActualComponentReserve ed a b C
    let S := samplingActualPairMarkStats ed h τ σ ℓ (fun m=>m∈bad) s t off
    (gainUniformMean A.gainAllTieChoices F+gainUniformMean T.gainAllTieChoices G-R)+
      gainSamplingPairMargin S ≤ gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t+
      gainRowDeletionEnvelope ed h τ σ p s+gainRowDeletionEnvelope ed h τ σ p t := by
  intro a b R S
  have H (c : E→Option V) (_ : c∈A.gainAllTieChoices) (d : E→Option V) (_ : d∈T.gainAllTieChoices) :
      (∑ C∈listedMatchingComponents ed a b,
        ∑ e∈actualComponentVertices ed a b C,gainDirtyMeanCost A T c d (K c) (Q d) e)-R ≤
      gainComponentNuTotal ed (priceHigh h τ Finset.univ) s t-gainSamplingPairMargin S := by
    have H := gain_pair_margin_finite_sum ed h τ σ ℓ (fun m=>m∈bad) s t off
      (fun C=>(∑ e∈actualComponentVertices ed a b C,gainDirtyMeanCost A T c d (K c) (Q d) e)-
        gainActualComponentReserve ed a b C)
      (fun C _=>gain_tested_component_upper ed h τ σ ℓ p _ s t C A T hA hT c d (K c) (Q d)
        hTest hs ht hS hM hi hli hmin (hKeepK c) (hKeepQ d) (hCovK c) (hCovQ d) hℓ off hOff)
    rw [Finset.sum_sub_distrib] at H
    change _-R+gainSamplingPairMargin S≤_ at H
    linarith only [H]
  have HT := gain_actual_pair_tie_upper ed h τ σ ℓ s t A T K Q F G DF DG hF hG R _ H
  have HE : gainUniformMean A.gainAllTieChoices DF≤gainRowDeletionEnvelope ed h τ σ p t :=
    (gain_uniform_mono _ (fun c _=>hDF c)).trans_eq
      (gain_uniform_const _ A.gainAllTieChoices_nonempty _)
  have HG : gainUniformMean T.gainAllTieChoices DG≤gainRowDeletionEnvelope ed h τ σ p s :=
    (gain_uniform_mono _ (fun d _=>hDG d)).trans_eq
      (gain_uniform_const _ T.gainAllTieChoices_nonempty _)
  linarith only [HT,HE,HG]

#print axioms gain_tested_good_pair
end
end FKS
