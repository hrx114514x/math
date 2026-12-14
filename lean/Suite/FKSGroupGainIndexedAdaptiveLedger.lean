import Suite.FKSGroupGainIndexedCatalogueAdaptive
import Suite.FKSGroupGainAdaptiveFlat

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C I₀ : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C] [Fintype I₀]
variable {ed : E→Finset V} {label : E→C}

def RetainedStarCatalogue.gainIndexedAdaptiveRemainder (B : RetainedStarCatalogue ed label)
    (x : E→ℝ) (sample : I₀→Finset E) (keep : I₀→E→Prop) (exceptional : I₀→Bool)
    (cover : I₀→E→E) (t : I₀) : ℝ :=
  ∑ j : {c : C // c∈B.stars},if B.creditData.active (sample t) j.1 then
    if exceptional t then 1 else
      let drop := B.gainStarDrop j (keep t)
      let fee := 26*(∑ e∈drop,edgeMass ed x e.1)
      if hh : 4≤((B.star j).two.subtype (fun e => e∉drop)).card then
        fee+((B.star j).gain_restrict_two drop hh).localResidual
          (fun e => (ed (cover t e.1.1)).card) (B.gainAdaptiveDouble (keep t) (sample t) j.1).isSome
      else fee
  else 0

/-- Exact bookkeeping for the full adaptive clipped catalogue. Rank
credits may overpay the tiny remaining parts (which need none);
every adaptive double term is spread over its literal avoiding members. -/
theorem RetainedStarCatalogue.gain_indexed_adaptive_catalogue_ledger
    (B : RetainedStarCatalogue ed label) (x : E→ℝ) (sample : I₀→Finset E) (p : I₀→ℝ)
    (keep : I₀→E→Prop) (exceptional : I₀→Bool) (cover : I₀→E→E)
    (hx : Feasible ed x) (hp : ∀ i,0≤p i) (hq : Law ed (pushWeights sample p)) (hmatch : ∀ i,0<p i→Matching ed (sample i))
    (hcl : CliquePartition ed label) (hmin : ∀ e,2≤(ed e).card)
    (hi : Function.Injective ed) (hw : ∀ e,edgeMass ed x e≤marginal (pushWeights sample p) e)
    (hCover : ∀ t,0<p t→∀ e,B.isLeaf e→keep t e→B.creditData.active (sample t) (label e)→
      cover t e∈sample t ∧ B.leaf e∈ed (cover t e)) :
    let w := edgeMass ed x
    let R (t : I₀) := (B.gainFilteredCreditData (keep t)).rankEvent (sample t)
    let I (t : I₀) := (B.gainFilteredCreditData (keep t)).intersectionEvent (sample t)
    (∑ j : {c : C // c∈B.stars},B.gainReservedDeficit x j.1)≤
      (∑ t,p t*((∑ e,∑ f,((if R t e f ∧ f∈sample t then rankCredit (ed f).card*w e else 0)+(if I t e f ∧ e∈sample t then 2*w f else 0)))+
        B.gainIndexedAdaptiveRemainder x sample keep exceptional cover t))+
      26*gainClipD ed Finset.univ (marginal (pushWeights sample p)) w := by
  classical
  dsimp only
  let J := {c : C // c∈B.stars}
  let w := edgeMass ed x
  let rank (t : I₀) (e : E) := (ed (cover t e)).card
  let drop (j : J) (t : I₀) := B.gainStarDrop j (keep t)
  let double (j : J) (t : I₀) := (B.gainAdaptiveDouble (keep t) (sample t) j.1).isSome
  let act (t : I₀) (c : C) := B.creditData.active (sample t) c
  let D (t : I₀) := B.gainFilteredCreditData (keep t)
  let F (t : I₀) (e : E) := rankCredit (rank t e)*w e
  let A (j : J) (t : I₀) :=
    if act t j.1 then ∑ e∈(B.star j).two.subtype (fun e => e∉drop j t),F t e.1.1 else 0
  let I (j : J) (t : I₀) :=
    if act t j.1 ∧ double j t=true then ∑ e∈(B.star j).avoid,(2:ℝ)*w e.1 else 0
  let Q (j : J) (t : I₀) := if act t j.1 then
    (B.star j).gain_adaptive_payment (fun e => x e.1) (drop j t)
      (fun e => rank t e.1) (double j t) (exceptional t) else 0
  let L (j : J) (t : I₀) := if act t j.1 then
    if exceptional t then 1 else
      let fee := 26*(∑ e∈drop j t,w e.1)
      if hh : 4≤((B.star j).two.subtype (fun e => e∉drop j t)).card then
        fee+((B.star j).gain_restrict_two (drop j t) hh).localResidual
          (fun e => rank t e.1.1) (double j t)
      else fee else 0
  have hw₀ (e : E) : 0≤w e := mul_nonneg
    (star_discount_nonneg ((by decide : 1≤2).trans (hmin e))) (hx.1 e)
  have HP := B.gain_indexed_adaptive_star_pay x sample p rank drop double exceptional hx hp hq hcl hmin hi
    (fun j t => B.gainStarDrop_subset j (keep t))
    (fun j t h => B.gain_adaptive_double_has_four j (keep t) (sample t) h)
    (fun t e => hmin (cover t e)) hw
  change _≤(∑ t,p t*(∑ j : J,Q j t))+_ at HP
  apply HP.trans
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro t _
  by_cases hz : p t=0
  · simp [hz]
  have ht : 0<p t := lt_of_le_of_ne (hp t) (Ne.symm hz)
  apply mul_le_mul_of_nonneg_left _ (hp t)
  have hA (j : J) : 0≤A j t := by
    unfold A
    split
    · exact Finset.sum_nonneg (fun e _ => mul_nonneg
        (rankCredit_nonneg ((by decide : 1≤2).trans (hmin (cover t e.1.1)))) (hw₀ e.1.1))
    · exact le_rfl
  have hI (j : J) : 0≤I j t := by
    unfold I
    split
    · exact Finset.sum_nonneg (fun e _ => mul_nonneg (by norm_num) (hw₀ e.1))
    · exact le_rfl
  have hQ (j : J) : Q j t≤A j t+I j t+L j t := by
    by_cases hc : act t j.1
    · cases hex : exceptional t
      · by_cases hh : 4≤((B.star j).two.subtype (fun e => e∉drop j t)).card
        · unfold Q A I L ActualStarPartition.gain_adaptive_payment
          simp only [hc,hex,if_true,Bool.false_eq_true,if_false,dif_pos hh]
          by_cases hd : double j t=true
          · simp only [hd,if_true]
            simp only [true_and,if_true,Finset.mul_sum]
            dsimp only [F,w,edgeMass,ActualStarPartition.gain_restrict_two]
            linarith
          · simp only [hd,if_false,add_zero]
            simp only [true_and,if_true,Finset.mul_sum]
            dsimp only [F,w,edgeMass,ActualStarPartition.gain_restrict_two]
            linarith
        · unfold Q L ActualStarPartition.gain_adaptive_payment
          simp only [hc,hex,if_true,Bool.false_eq_true,if_false,dif_neg hh]
          dsimp only [w,edgeMass]
          linarith only [hA j,hI j]
      · unfold Q L ActualStarPartition.gain_adaptive_payment
        simp only [hc,hex,if_true]
        linarith only [hA j,hI j]
    · simp [Q,A,I,L,hc]
  have HA : (∑ j : J,A j t)=∑ e,∑ f,creditRank ed w (D t).rankEvent (sample t) e f := by
    have HE := B.gain_all_live_leaves_flat (keep t) (act t) (F t)
    change (∑ j : J,A j t)=_ at HE
    rw [HE]
    rw [(D t).rankCredit_id (sample t) w (cover t) (hmatch t ht) hmin
      (fun e he ha => hCover t ht e he.1 he.2 ha)]
    apply Finset.sum_congr rfl
    intro e _
    exact if_congr Iff.rfl rfl rfl
  have HI : (∑ j : J,I j t)=∑ e,∑ f,creditIntersection w (D t).intersectionEvent (sample t) e f := by
    calc
      _ = ∑ j : J,if act t j.1 ∧ (B.gainAdaptiveDouble (keep t) (sample t) j.1).isSome=true then
          ∑ e∈(B.star j).avoid,(2:ℝ)*w e.1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        exact if_congr Iff.rfl rfl rfl
      _ = ∑ e,if B.avoids e ∧ act t (label e) ∧
          (B.gainAdaptiveDouble (keep t) (sample t) (label e)).isSome=true then 2*w e else 0 := by
        have H := B.all_avoids_flat (fun j => act t j ∧ (B.gainAdaptiveDouble (keep t) (sample t) j).isSome=true)
          (fun e => (2:ℝ)*w e)
        refine Eq.trans ?_ (Eq.trans H ?_)
        · apply Finset.sum_congr rfl
          intro j _
          split <;> first | rfl | (split <;> simp_all)
        · apply Finset.sum_congr rfl
          intro e _
          split <;> first | rfl | (split <;> simp_all)
      _ = _ := by
        rw [(D t).intersectionCredit_id (sample t) w]
        apply Finset.sum_congr rfl
        intro e _
        exact if_congr Iff.rfl rfl rfl
  have HL : (∑ j : J,L j t)=B.gainIndexedAdaptiveRemainder x sample keep exceptional cover t := rfl
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => hQ j)
  simp only [Finset.sum_add_distrib] at H ⊢
  rw [HA,HI,HL] at H
  exact H

#print axioms RetainedStarCatalogue.gain_indexed_adaptive_catalogue_ledger
end
end FKS
