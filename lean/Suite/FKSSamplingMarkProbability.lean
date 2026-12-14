import Suite.FKSSamplingB6CycleOffer

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Once the actual third-draw opening is proved on the uncovered-point
event, the manuscript's one-third lower mark probability follows for
the union of the two allowed original sides. -/
theorem actual_B6_mark_probability_from_opening (ed : E→Finset V) (h x : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t : Finset E)
    (v : V) (e₁ e₂ : E) (hf₁ : e₁∈priceHigh h τ s) (hf₂ : e₂∈priceHigh h τ t)
    (hx : Feasible ed x) (hp : Law ed P) (hr : ∀ e,2≤(ed e).card)
    (hMarg : ∀ e,rankFactor (ed e).card*marginal P e≤x e)
    (hOpen : ∀ u,0<P u → pointUncoveredHigh ed h τ v u →
      SamplingB6NewMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u e₂ hf₂) ∨
      SamplingB6NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u e₁ hf₁)) :
    1/3≤sampleBadMass P (fun u=>
      SamplingB6NewMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u e₂ hf₂) ∨
      SamplingB6NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u e₁ hf₁)) := by
  classical
  have H := opening_path_miss_probability ed x h P τ v hx hMarg hp.1 hp.2.1 hr
  apply H.trans
  unfold sampleBadMass samplingEventMass
  apply Finset.sum_le_sum
  intro u _
  split_ifs with HU HM
  · exact le_rfl
  · by_cases HH : 0<P u
    · exact (HM (hOpen u HH HU)).elim
    · rw [le_antisymm (le_of_not_gt HH) (hp.1 u)]
  · exact hp.1 u
  · exact le_rfl

#print axioms actual_B6_mark_probability_from_opening
end
end FKS
