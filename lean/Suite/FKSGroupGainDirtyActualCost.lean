import Suite.FKSGroupGainProjectedPivotFee

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

structure GainDirtyCostRow (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E → Option V) where
  cat : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c)
  keep : GainHighLabelType h τ → Prop
  cover : GainHighLabelType h τ → GainHighLabelType h τ

def GainDirtyCostRow.pivotFee (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E → Option V)
    (K : GainDirtyCostRow A c) (t : Finset E) (f : GainHighLabelType h τ) : ℝ :=
  K.cat.gainPivotResidual K.keep (gainHighProject (priceHigh h τ Finset.univ) t) K.cover f

def gainHighLabelOfCut (h : E → ℝ) (τ : ℝ) (s : Finset E) (e : ↥(priceHigh h τ s)) : GainHighLabelType h τ :=
  ⟨e.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e.2).2⟩⟩

def gainDirtyRawCost (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (T : TolerantSamplingDraw ed h t τ σ ℓ) (c d : E → Option V)
    (K : GainDirtyCostRow A c) (Q : GainDirtyCostRow T d) (e : ↥(priceHigh h τ s)⊕↥(priceHigh h τ t)) : ℝ :=
    e.elim (fun f=>gainRobustOrdinary ed (T.kept d) f.1+K.pivotFee A c t (gainHighLabelOfCut h τ s f))
      (fun f=>gainRobustOrdinary ed (A.kept c) f.1+Q.pivotFee T d s (gainHighLabelOfCut h τ t f))

/-- The dirty gain upper margin with literal opposite ordinary fees
and real adaptive pure residuals. Nothing about clean flipping is
assumed. The paid reserve is isolated as a nonnegative ledger
attributed only to the appropriate high-rank neighbor leaves. -/
theorem gain_actual_dirty_cost_margin
    (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (T : TolerantSamplingDraw ed h t τ σ ℓ) (c d : E → Option V)
    (K : GainDirtyCostRow A c) (Q : GainDirtyCostRow T d)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (hs : Matching ed s) (ht : Matching ed t) (hi : Function.Injective ed)
    (hmin : ∀ e,2 ≤ (ed e).card)
    (rs : (↥(priceHigh h τ s)⊕↥(priceHigh h τ t)) → ℝ) :
    let a := priceHigh h τ s
    let b := priceHigh h τ t
    let U := actualComponentVertices ed a b C
    let ν := 2*((actualComponentLinks ed a b C).card:ℝ)-(U.card:ℝ)
    let rank := fun e : ↥a⊕↥b=>e.elim (fun g=>(ed g.1).card) (fun g=>(ed g.1).card)
    3 ≤ U.card  → 
    (∀ e∈U,0 ≤ rs e)  → 
    (∀ e∈U,∀ f∈gainActualNbr ed a b e,rank e=2 → (gainActualNbr ed a b e).card=1 → 
      5 ≤ rank f → 1/21 ≤ rs e)  → 
    ν/20000-2 ≤ ν-∑ e∈U,(gainDirtyRawCost A T c d K Q e-rs e) := by
  dsimp only
  intro h3 hRs hPaid
  have hS : Matching ed (priceHigh h τ s) := matching_subset (Finset.filter_subset _ _) hs
  have hT : Matching ed (priceHigh h τ t) := matching_subset (Finset.filter_subset _ _) ht
  let fee := gainDirtyRawCost A T c d K Q
  have hUnit (e : ↥(priceHigh h τ s)⊕↥(priceHigh h τ t)) :
      fee e ≤ 1 ∧ (3 ≤ e.elim (fun g=>(ed g.1).card) (fun g=>(ed g.1).card)  →  fee e ≤ 20/21) := by
    cases e with
    | inl f =>
      exact gain_projected_pivot_fee_unit (t:=t) A c K.cat K.keep K.cover (T.kept d)
        (gainHighLabelOfCut h τ s f) (hmin f.1)
    | inr f =>
      exact gain_projected_pivot_fee_unit (t:=s) T d Q.cat Q.keep Q.cover (A.kept c)
        (gainHighLabelOfCut h τ t f) (hmin f.1)
  apply gain_actual_dirty_component_margin ed (priceHigh h τ s) (priceHigh h τ t) C
    (fun e=>fee e-rs e) hS hT hmin h3
  · intro e he
    linarith only [hRs e he,(hUnit e).1]
  · intro e he hr
    linarith only [hRs e he,(hUnit e).2 hr]
  · intro e he hr hd
    cases e with
    | inl f =>
      rw [gain_actual_nbr_left_card] at hd
      have H := gain_projected_pivot_nonleaf_two_fee A c K.cat K.keep K.cover (T.kept d)
        (gainHighLabelOfCut h τ s f) hr ht hd hi
      change fee (.inl f) ≤ 2/3 at H
      linarith only [H,hRs (.inl f) he]
    | inr f =>
      rw [gain_actual_nbr_right_card] at hd
      have H := gain_projected_pivot_nonleaf_two_fee T d Q.cat Q.keep Q.cover (A.kept c)
        (gainHighLabelOfCut h τ t f) hr hs hd hi
      change fee (.inr f) ≤ 2/3 at H
      linarith only [H,hRs (.inr f) he]
  · intro e he f hf he2 hDeg hf5
    linarith only [(hUnit e).1,hPaid e he f hf he2 hDeg hf5]

#print axioms gain_actual_dirty_cost_margin
end
end FKS
