import Suite.FKSGroupGainRowDecompose
import Suite.FKSGroupGainDirtyMean
import Suite.FKSSamplingActualMarkStats

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Uniform tie expectation of the exact raw row. Residuals may depend
arbitrarily on the chosen tuple. The ordinary part is averaged only once. -/
theorem gain_actual_pair_tie_upper
    (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ) (s t : Finset E)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (K : ∀ c,GainDirtyCostRow A c) (Q : ∀ d,GainDirtyCostRow T d)
    (F G DF DG : (E → Option V) → ℝ)
    (hF : ∀ c,F c =
      (∑ e : ↥(priceHigh h τ t),gainRobustOrdinary ed (A.kept c) e.1)+
      (∑ e : ↥(priceHigh h τ s),(K c).pivotFee A c t (gainHighLabelOfCut h τ s e))+DF c)
    (hG : ∀ d,G d =
      (∑ e : ↥(priceHigh h τ s),gainRobustOrdinary ed (T.kept d) e.1)+
      (∑ e : ↥(priceHigh h τ t),(Q d).pivotFee T d s (gainHighLabelOfCut h τ t e))+DG d)
    (R U : ℝ)
    (H : ∀ c∈A.gainAllTieChoices,∀ d∈T.gainAllTieChoices,
      (∑ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
        ∑ e∈actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C,
          gainDirtyMeanCost A T c d (K c) (Q d) e) - R ≤ U) :
    gainUniformMean A.gainAllTieChoices F+gainUniformMean T.gainAllTieChoices G-R ≤
      U+gainUniformMean A.gainAllTieChoices DF+gainUniformMean T.gainAllTieChoices DG := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let Oa := ∑ e : ↥a,T.gainMeanOrdinary e.1
  let Ob := ∑ e : ↥b,A.gainMeanOrdinary e.1
  let Ra (c : E → Option V) := ∑ e : ↥a,(K c).pivotFee A c t (gainHighLabelOfCut h τ s e)
  let Rb (d : E → Option V) := ∑ e : ↥b,(Q d).pivotFee T d s (gainHighLabelOfCut h τ t e)
  have HF : gainUniformMean A.gainAllTieChoices F=
      Ob+gainUniformMean A.gainAllTieChoices Ra+gainUniformMean A.gainAllTieChoices DF := by
    rw [show F=(fun c=>(∑ e : ↥b,gainRobustOrdinary ed (A.kept c) e.1)+Ra c+DF c) from funext hF,
      gain_uniform_add,gain_uniform_add,gain_uniform_sum]
    rfl
  have HG : gainUniformMean T.gainAllTieChoices G=
      Oa+gainUniformMean T.gainAllTieChoices Rb+gainUniformMean T.gainAllTieChoices DG := by
    rw [show G=(fun c=>(∑ e : ↥a,gainRobustOrdinary ed (T.kept c) e.1)+Rb c+DG c) from funext hG,
      gain_uniform_add,gain_uniform_add,gain_uniform_sum]
    rfl
  have H' (c : E→Option V) (hc : c∈A.gainAllTieChoices)
      (d : E→Option V) (hd : d∈T.gainAllTieChoices) : Ra c+Rb d+(Oa+Ob-R)≤U := by
    have J := H c hc d hd
    rw [gain_actual_component_sum_partition] at J
    simp only [Fintype.sum_sum_type,gainDirtyMeanCost,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib] at J
    change (Oa+Ra c)+(Ob+Rb d)-R≤U at J
    linarith only [J]
  have HW := gain_uniform_upper_two A.gainAllTieChoices T.gainAllTieChoices
    A.gainAllTieChoices_nonempty T.gainAllTieChoices_nonempty Ra Rb (Oa+Ob-R) U H'
  linarith only [HF,HG,HW]

#print axioms gain_actual_pair_tie_upper
end
end FKS
