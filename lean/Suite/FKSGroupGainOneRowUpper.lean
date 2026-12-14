import Suite.FKSGroupGainRowDecompose
import Suite.FKSGroupGainAdaptiveFeeProject
import Suite.FKSGroupGainOrdinaryFeeBound

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2250000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainRowDeletionEnvelope (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (p : Finset E→ℝ) (t : Finset E) : ℝ :=
  ∑ e∈priceHigh h τ Finset.univ,if σ*τ<gainLowCost ed h (priceHigh h τ Finset.univ) t e
    then 26*marginal p e else 0

theorem gain_one_row_deletion_envelope (ed : E→Finset V) (h x : E→ℝ) (τ σ : ℝ)
    (p : Finset E→ℝ) (t : Finset E) (hp : ∀ s,0≤p s)
    (hw : ∀ e∈priceHigh h τ Finset.univ,0≤edgeMass ed x e ∧ edgeMass ed x e≤marginal p e)
    {label : GainHighLabelType h τ→GainHighLabelType h τ⊕GainHighLabelType h τ}
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) label) :
    let H := priceHigh h τ Finset.univ
    let keep (e : GainHighLabelType h τ) := gainLowCost ed h H t e.1≤σ*τ
    let x' (e : GainHighLabelType h τ) := x e.1
    (∑ j : {z // z∈B.stars},B.gainLiveDropFee x' keep (gainHighProject H t) j) ≤
       gainRowDeletionEnvelope ed h τ σ p t := by
  classical
  intro H keep x'
  have HF := B.gain_adaptive_removal_fee_flat keep
    (B.creditData.active (gainHighProject H t)) (fun e=>edgeMass ed x e.1) (fun e=>(hw e.1 e.2).1)
  have HE (e : GainHighLabelType h τ) :
      edgeMass (fun e : GainHighLabelType h τ=>ed e.1) x' e = edgeMass ed x e.1 := rfl
  refine le_trans (le_trans ?_ HF) ?_
  · apply Finset.sum_le_sum
    intro j hj
    unfold RetainedStarCatalogue.gainLiveDropFee
    split
    · simp only [HE,Finset.mul_sum]
      exact le_rfl
    · exact le_rfl
  · unfold gainRowDeletionEnvelope
    change _ ≤ ∑ e∈H,if σ*τ<gainLowCost ed h H t e then 26*marginal p e else 0
    have HEq : (∑ e : GainHighLabelType h τ,if σ*τ<gainLowCost ed h H t e.1 then 26*marginal p e.1 else 0) =
        ∑ e∈H,if σ*τ<gainLowCost ed h H t e then 26*marginal p e else 0 :=
      (Finset.sum_subtype H (p:=fun e : E=>e∈H) (fun _=>Iff.rfl)
        (fun e=>if σ*τ<gainLowCost ed h H t e then 26*marginal p e else 0)).symm
    rw [← HEq]
    apply Finset.sum_le_sum
    intro e he
    by_cases hK : keep e
    · simp [keep] at hK
      simp [keep,hK,not_lt_of_ge hK]
    · have H' : σ*τ<gainLowCost ed h H t e.1 := lt_of_not_ge hK
      simp only [hK,H',not_false_eq_true,if_true]
      exact mul_le_mul_of_nonneg_left (hw e.1 e.2).2 (by norm_num)

theorem gain_row_deletion_envelope_mean (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (p : Finset E→ℝ) (hp : ∀ s,0≤p s) (hτ : 0<τ) (hσ : 0<σ) (hh : ∀ e,0≤h e) :
    (∑ t,p t*gainRowDeletionEnvelope ed h τ σ p t) ≤
      (26/σ)*gainExpectedLowPair ed h (priceHigh h τ Finset.univ) τ p :=
  gain_deletion_fee_control ed _ h (marginal p) p σ τ 26 hσ hτ (by norm_num) hp hh (fun _ _=>le_rfl)

theorem gain_row_bad_recipient_bound
    {ed : E→Finset V} {label : E→E⊕E} {I : Type} [Fintype I]
    (x : E→ℝ) (s : Finset E) (v₀ : V)
    (hx : Feasible ed x) (hcl : CliquePartition ed label)
    (hmin : ∀ e,2≤(ed e).card) (hi : Function.Injective ed)
    (sample : I→Finset E) (keep : I→E→Prop) (exceptional : I→Bool)
    (cover : I→E→E) (t : I) (ht : exceptional t=true) :
    let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
    B.gainIndexedAdaptiveRemainder x sample keep exceptional cover t ≤ (s.card:ℝ) := by
  classical
  intro B
  have H : (B.stars.card:ℝ)≤s.card := by
    exact_mod_cast (show B.stars.card≤s.card from
      (Finset.card_le_card (s:=B.stars) (t:=s.image Sum.inl) (fun _ hl=>gain_reserved_catalogue_star_pivot hl)).trans
      (Finset.card_image_le))
  apply le_trans _ H
  unfold RetainedStarCatalogue.gainIndexedAdaptiveRemainder
  have HQ := Finset.sum_le_sum (s:=(Finset.univ : Finset {z // z∈B.stars})) (g:=fun _=>(1:ℝ))
    (f:=fun j=>if B.creditData.active (sample t) j.1 then 1 else 0)
    (fun j _=>by dsimp only; split <;> norm_num)
  simpa [ht] using HQ

#print axioms gain_one_row_deletion_envelope
#print axioms gain_row_bad_recipient_bound
end
end FKS
