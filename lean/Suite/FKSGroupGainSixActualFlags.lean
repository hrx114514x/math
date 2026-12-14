import Suite.FKSGroupGainTripleActual
import Suite.FKSGroupGainSixMixed
import Suite.FKSGroupComponentCatalogueSix

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1950000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanCostRow.actual_three_two_zero
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (h3 : b.card  ≤  3) (hRank : rankList222 ed b) : K.residual C A T c=0 := by
  classical
  let H := priceHigh h τ Finset.univ
  let ed' (e : GainHighLabelType h τ) := ed e.1
  have hLI : LinearIndependent ℝ (fun e : GainHighLabelType h τ=>fun v : V=>incidence ed' v e) :=
    hli.comp _ Subtype.val_injective
  unfold GainCleanCostRow.residual
  apply Finset.sum_eq_zero
  intro j hj
  exact K.B.gain_live_residual_three_twos_zero K.keep (gainHighProject H t) (gainHighProject H b) K.cover
    j hLI C.projected_right_subset (C.projected_right_card.symm ▸ h3)
    (fun e he=>hRank e.1 ((gainHighProject_mem H b e).mp he))
    (K.projected_cover_in_right C A T c ht j hj)

theorem GainCleanComponent.right_degree_sum
    (C : GainCleanComponent ed h τ σ s t a b) :
    (∑ e∈b,(blockers ed (priceHigh h τ s) e).card)=(componentLinks ed a b).card := by
  rw [← componentLinks_card_swap ed b a,componentLinks_card_left_degrees]
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  ext e
  simp only [blockers,Finset.mem_filter]
  constructor
  · intro H
    exact ⟨C.forwardClosed (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr H⟩),H.2⟩
  · intro H
    exact ⟨C.left H.1,H.2⟩

theorem GainCleanCostRow.no_mixed_six_flag_when_rejected
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (hi : Function.Injective ed) (hb3 : b.card=3) (hL : (componentLinks ed a b).card=5)
    (ha2 : rankList222 ed a) (hbR : rankList223 ed b)
    (hAU : ∀ e∈a,T.usable e) (hBU : ∀ e∈b,A.usable e)
    (hAR : ∀ e∈a,ℓ*τ<T.offset e) (hBR : ∀ e∈b,ℓ*τ<A.offset e) :
    ¬K.sixFlag C A T c := by
  intro H
  obtain ⟨L,hLC⟩ := K.actual_six_flag_geometry C A T c
    (fun e he=>by rw [ha2 e he]; decide) H
  exact C.mixed_six_leaf_exclusion A T c L.pivot L.live L.center L.leaf hi ht L.pivot_mem
    (ha2 L.pivot L.pivot_mem) hLC.ge (fun e he=>(L.form e he).2) L.kept L.clean_incoming L.post_test
    L.missing_center hb3 (rankList223_rank_sum ed b hb3 hbR) (C.right_degree_sum.trans hL)
    (hAU L.pivot L.pivot_mem) (hAR L.pivot L.pivot_mem) hBU hBR

theorem GainCleanCostRow.no_double_six_flag
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t) (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (ha3 : a.card=3) (hb3 : b.card=3) (hL : 5  ≤  (componentLinks ed a b).card)
    (haR : rankList223 ed a) (hbR : rankList223 ed b) :
    ¬(K.sixFlag C A T c ∧ Q.sixFlag C.symm T A d) := by
  rintro ⟨HK,HQ⟩
  obtain ⟨LK,hLK⟩ := K.actual_six_flag_geometry C A T c (rankList223_rank_le ed a haR) HK
  obtain ⟨LQ,hLQ⟩ := Q.actual_six_flag_geometry C.symm T A d (rankList223_rank_le ed b hbR) HQ
  have HA := rankList223_rank_sum ed a ha3 haR
  have HB := rankList223_rank_sum ed b hb3 hbR
  exact C.two_six_leaf_exclusion A T c d LK LQ hs ht hli hLK.ge hLQ.ge (by omega) hL

#print axioms GainCleanCostRow.no_mixed_six_flag_when_rejected
#print axioms GainCleanCostRow.no_double_six_flag
end
end FKS
