import Suite.FKSGroupGainDirtyClosed
import Suite.FKSGroupGainUniformLedger

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

def gainDirtyMeanCost (A : TolerantSamplingDraw ed h s τ σ ℓ)
    (T : TolerantSamplingDraw ed h t τ σ ℓ) (c d : E → Option V)
    (K : GainDirtyCostRow A c) (Q : GainDirtyCostRow T d) (e : ↥(priceHigh h τ s)⊕↥(priceHigh h τ t)) : ℝ :=
    e.elim (fun f=>T.gainMeanOrdinary f.1+K.pivotFee A c t (gainHighLabelOfCut h τ s f))
      (fun f=>A.gainMeanOrdinary f.1+Q.pivotFee T d s (gainHighLabelOfCut h τ t f))

/-- The dirty gain upper margin with literal opposite ordinary fees
and real adaptive pure residuals. Nothing about clean flipping is
assumed. The paid reserve is isolated as a nonnegative ledger
attributed only to the appropriate high-rank neighbor leaves. -/
theorem gain_actual_dirty_mean_margin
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
    ν/20000-2 ≤ ν-∑ e∈U,(gainDirtyMeanCost A T c d K Q e-rs e) := by
  dsimp only
  intro h3 hRs hPaid
  have hS : Matching ed (priceHigh h τ s) := matching_subset (Finset.filter_subset _ _) hs
  have hT : Matching ed (priceHigh h τ t) := matching_subset (Finset.filter_subset _ _) ht
  let fee := gainDirtyMeanCost A T c d K Q
  have unitAux {u v : Finset E} (D : TolerantSamplingDraw ed h u τ σ ℓ)
      (S : TolerantSamplingDraw ed h v τ σ ℓ) (z : E → Option V) (W : GainDirtyCostRow D z)
      (g : GainHighLabelType h τ) :
      S.gainMeanOrdinary g.1+W.pivotFee D z v g ≤ 1 ∧
      (3 ≤ (ed g.1).card → S.gainMeanOrdinary g.1+W.pivotFee D z v g ≤ 20/21) := by
    constructor
    · have H := gain_uniform_mono S.gainAllTieChoices (F:=fun j=>gainRobustOrdinary ed (S.kept j) g.1+
          W.pivotFee D z v g) (G:=fun _=>1)
          (fun j _=>(gain_projected_pivot_fee_unit (t:=v) D z W.cat W.keep W.cover (S.kept j) g (hmin g.1)).1)
      simpa only [gain_uniform_add,gain_uniform_const _ S.gainAllTieChoices_nonempty] using H
    · intro h3
      have H := gain_uniform_mono S.gainAllTieChoices (F:=fun j=>gainRobustOrdinary ed (S.kept j) g.1+
          W.pivotFee D z v g) (G:=fun _=>20/21)
          (fun j _=>(gain_projected_pivot_fee_unit (t:=v) D z W.cat W.keep W.cover (S.kept j) g (hmin g.1)).2 h3)
      simpa only [gain_uniform_add,gain_uniform_const _ S.gainAllTieChoices_nonempty] using H
  have hUnit (e : ↥(priceHigh h τ s)⊕↥(priceHigh h τ t)) :
      fee e ≤ 1 ∧ (3 ≤ e.elim (fun g=>(ed g.1).card) (fun g=>(ed g.1).card) → fee e ≤ 20/21) := by
    cases e with
    | inl f => exact unitAux A T c K (gainHighLabelOfCut h τ s f)
    | inr f => exact unitAux T A d Q (gainHighLabelOfCut h τ t f)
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
      have H₀ := gain_uniform_mono T.gainAllTieChoices
        (F:=fun j=>gainRobustOrdinary ed (T.kept j) f.1+K.pivotFee A c t (gainHighLabelOfCut h τ s f))
        (G:=fun _=>2/3) (fun j _=>gain_projected_pivot_nonleaf_two_fee A c K.cat K.keep K.cover (T.kept j)
          (gainHighLabelOfCut h τ s f) hr ht hd hi)
      have H : fee (.inl f) ≤ 2/3 := by
        simpa only [gain_uniform_add,gain_uniform_const _ T.gainAllTieChoices_nonempty] using H₀
      linarith only [H,hRs (.inl f) he]
    | inr f =>
      rw [gain_actual_nbr_right_card] at hd
      have H₀ := gain_uniform_mono A.gainAllTieChoices
        (F:=fun j=>gainRobustOrdinary ed (A.kept j) f.1+Q.pivotFee T d s (gainHighLabelOfCut h τ t f))
        (G:=fun _=>2/3) (fun j _=>gain_projected_pivot_nonleaf_two_fee T d Q.cat Q.keep Q.cover (A.kept j)
          (gainHighLabelOfCut h τ t f) hr hs hd hi)
      have H : fee (.inr f) ≤ 2/3 := by
        simpa only [gain_uniform_add,gain_uniform_const _ A.gainAllTieChoices_nonempty] using H₀
      linarith only [H,hRs (.inr f) he]
  · intro e he f hf he2 hDeg hf5
    linarith only [(hUnit e).1,hPaid e he f hf he2 hDeg hf5]

theorem gain_actual_dirty_mean_closed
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
    ν/20000-2≤ν-((∑ e∈U,gainDirtyMeanCost A T c d K Q e)-reserve) := by
  dsimp only
  have H := gain_actual_dirty_mean_margin A T c d K Q C hs ht hi hmin _ h3
    (fun e _=>gainDirtyLeafReserve_nonneg ed _ _ e)
    (fun e _ f hf hr _ hq=>gainDirtyLeafReserve_covers_paid ed _ _ e f hr hf hq)
  rw [Finset.sum_sub_distrib] at H
  have HR := gain_leaf_reserve_bounded_by_component_reserve ed (priceHigh h τ s) (priceHigh h τ t) C hmin
  linarith only [H,HR]

#print axioms gain_actual_dirty_mean_closed
end
end FKS
