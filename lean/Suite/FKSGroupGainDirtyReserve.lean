import Suite.FKSGroupGainDirtyActualCost
import Suite.FKSGroupGainStaticMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainTaggedRank (ed : E→Finset V) (s t : Finset E) (u : ↥s⊕↥t) : ℕ :=
  u.elim (fun f=>(ed f.1).card) (fun f=>(ed f.1).card)

def gainDirtyLeafReserve (ed : E→Finset V) (s t : Finset E) (u : ↥s⊕↥t) : ℝ :=
  if gainTaggedRank ed s t u=2 then
    ∑ v∈(gainActualNbr ed s t u).filter (fun v=>5≤gainTaggedRank ed s t v),
      (99/100)*gainStaticRankReserve 2 (gainTaggedRank ed s t v)
  else 0

theorem gainDirtyLeafReserve_nonneg (ed : E→Finset V) (s t : Finset E) (u : ↥s⊕↥t) :
    0≤gainDirtyLeafReserve ed s t u := by
  unfold gainDirtyLeafReserve
  split
  · exact Finset.sum_nonneg fun f hf=>mul_nonneg (by norm_num)
      (gainStaticRankReserve_nonneg (by decide)
        ((by decide : 1≤5).trans (Finset.mem_filter.mp hf).2))
  · exact le_rfl

theorem gainDirtyLeafReserve_covers_paid (ed : E→Finset V) (s t : Finset E)
    (u v : ↥s⊕↥t) (hU : gainTaggedRank ed s t u=2)
    (hAdj : v∈gainActualNbr ed s t u) (hV : 5≤gainTaggedRank ed s t v) :
    (1/21:ℝ)≤gainDirtyLeafReserve ed s t u := by
  unfold gainDirtyLeafReserve
  rw [if_pos hU]
  exact (gain_two_high_reserve hV).le.trans (Finset.single_le_sum (fun f hf=>
    mul_nonneg (by norm_num) (gainStaticRankReserve_nonneg (by decide)
      ((by decide : 1≤5).trans (Finset.mem_filter.mp hf).2)))
    (Finset.mem_filter.mpr ⟨hAdj,hV⟩))

/-- On an actual dirty component the required saved leaf charge is
covered by the discounted large-rank link reserve. -/
theorem gain_actual_dirty_margin_with_leaf_reserve
    {ed : E→Finset V} {h : E→ℝ} {s t : Finset E} {τ σ ℓ : ℝ}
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
    ν/20000-2≤ν-∑ e∈U,(gainDirtyRawCost A T c d K Q e-gainDirtyLeafReserve ed a b e) :=
  gain_actual_dirty_cost_margin A T c d K Q C hs ht hi hmin _ h3
    (fun e _=>gainDirtyLeafReserve_nonneg ed _ _ e)
    (fun e _ f hf hr _ hq=>gainDirtyLeafReserve_covers_paid ed _ _ e f hr hf hq)

#print axioms gain_actual_dirty_margin_with_leaf_reserve
end
end FKS
