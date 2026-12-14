import Suite.FKSGroupGainReserveAttribution

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

/-- Complete actual local upper bound for a dirty component of order
at least three, before the separately named exceptional/deletion
charges. Uses precisely the catalogue residuals and no reserve
outside that graph component. -/
theorem gain_actual_dirty_closed
    (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (T : TolerantSamplingDraw ed h t τ σ ℓ) (c d : E→Option V)
    (K : GainDirtyCostRow A c) (Q : GainDirtyCostRow T d)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (hs : Matching ed s) (ht : Matching ed t) (hi : Function.Injective ed)
    (hmin : ∀ e,2≤(ed e).card)
    (h3 : 3≤(actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card) :
    let a := priceHigh h τ s
    let b := priceHigh h τ t
    let U := actualComponentVertices ed a b C
    let ν := 2*((actualComponentLinks ed a b C).card:ℝ)-(U.card:ℝ)
    let reserve := ∑ k∈actualComponentLinks ed a b C,(99/100)*
      gainLinkReserve ed Finset.univ (fun e f=>gainStaticRankReserve (ed e).card (ed f).card) k.1.1 k.2.1
    ν/20000-2≤ν-((∑ e∈U,gainDirtyRawCost A T c d K Q e)-reserve) := by
  dsimp only
  have H := gain_actual_dirty_margin_with_leaf_reserve A T c d K Q C hs ht hi hmin h3
  dsimp only at H
  rw [Finset.sum_sub_distrib] at H
  have HR := gain_leaf_reserve_bounded_by_component_reserve ed (priceHigh h τ s) (priceHigh h τ t) C hmin
  linarith only [H,HR]

#print axioms gain_actual_dirty_closed
end
end FKS
