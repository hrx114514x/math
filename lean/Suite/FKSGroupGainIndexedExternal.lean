import Suite.FKSGroupGainExternalShift
import Suite.FKSGroupGainHighProjection

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C I : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype I]

theorem gain_indexed_credit_on_event_le_marginal (sample : I→Finset E) (p : I→ℝ)
    (event : I→Prop) (e : E) (a : ℝ) (hp : ∀ i,0≤p i) (ha : 0≤a) :
    (∑ i,if event i ∧ e∈sample i then p i*a else 0)≤a*marginal (pushWeights sample p) e := by
  classical
  rw [pushWeights_marginal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : e∈sample i <;> by_cases hh : event i <;>
    simp [h,hh,mul_comm,mul_nonneg,ha,hp i]

/-- Actual outcome-dependent external credit events, with the other
matching still sampled at z and the client demands clipped to w.
Includes the deterministic reserve and charges only 3 D′ per orientation. -/
theorem gain_external_indexed_charges_with_reserve
    (ed : E→Finset V) (label : E→C) (x : E→ℝ) (sample : I→Finset E) (p : I→ℝ)
    (r d : I→E→E→Prop)
    (hmin : ∀ e,2≤(ed e).card) (hx : ∀ e,0≤x e) (hp : ∀ t,0≤p t)
    (hw : ∀ e,edgeMass ed x e≤marginal (pushWeights sample p) e)
    (hr : ∀ t e f,r t e f→mixedExternalBudget ed label e f)
    (hd : ∀ t e f,d t e f→mixedExternalBudget ed label e f ∧ 2≤overlap ed e f) :
    let w := edgeMass ed x
    (∑ t,p t*(∑ e,∑ f,((if r t e f ∧ f∈sample t then rankCredit (ed f).card*w e else 0)+(if d t e f ∧ e∈sample t then 2*w f else 0))))+
      (∑ e,∑ f,gainExternalRankReserve ed label w e f)≤
        externalCost label ed x+3*gainClipD ed Finset.univ (marginal (pushWeights sample p)) w := by
  classical
  dsimp only
  let w := edgeMass ed x
  let z := marginal (pushWeights sample p)
  let a (e f : E) := if mixedExternalBudget ed label e f then rankCredit (ed f).card else 0
  let b (f e : E) := if mixedExternalBudget ed label e f ∧ 2≤overlap ed e f then (2:ℝ) else 0
  have hW (e : E) : 0≤w e ∧ w e≤z e :=
    ⟨mul_nonneg (star_discount_nonneg ((by decide : 1≤2).trans (hmin e))) (hx e),hw e⟩
  have hn (e f : E) (h : Disjoint (ed e) (ed f)) : ¬mixedExternalBudget ed label e f := by
    intro HB
    have H : overlap ed e f=0 := by
      simp [overlap,Finset.disjoint_iff_inter_eq_empty.mp h]
    linarith only [H,HB.2.2.2]
  have HA := gain_external_clip_error_univ ed z w a 1 (by norm_num) hW
    (fun e f => by unfold a; split; exact min_le_left _ _; norm_num)
    (fun e f h => if_neg (hn e f h))
  have HB := gain_external_clip_error_univ ed z w b 2 (by norm_num) hW
    (fun e f => by unfold b; split <;> norm_num)
    (fun e f h => if_neg (fun H => hn f e h.symm H.1))
  have CR (e f : E) : (∑ t,p t*(if r t e f ∧ f∈sample t then rankCredit (ed f).card*w e else 0))≤a e f*w e*z f := by
    by_cases H : mixedExternalBudget ed label e f
    · rw [show a e f = _ from if_pos H]
      simpa only [mul_ite,mul_zero] using gain_indexed_credit_on_event_le_marginal sample p (fun t => r t e f) f
        (rankCredit (ed f).card*w e) hp (mul_nonneg
          (rankCredit_nonneg (show 1≤(ed f).card by have := hmin f; omega)) (hW e).1)
    · have HR (t : I) : ¬r t e f := fun K => H (hr t e f K)
      simp [a,H,HR]
  have CI (e f : E) : (∑ t,p t*(if d t e f ∧ e∈sample t then 2*w f else 0))≤b f e*w f*z e := by
    by_cases H : mixedExternalBudget ed label e f ∧ 2≤overlap ed e f
    · rw [show b f e = _ from if_pos H]
      simpa only [mul_ite,mul_zero] using gain_indexed_credit_on_event_le_marginal sample p (fun t => d t e f) e
        (2*w f) hp (mul_nonneg (by norm_num) (hW f).1)
    · have HD (t : I) : ¬d t e f := fun K => H (hd t e f K)
      simp [b,H,HD]
  have sum_swap (F : I→E→E→ℝ) :
      (∑ t,p t*(∑ e,∑ f,F t e f))=∑ e,∑ f,∑ t,p t*F t e f := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have HC : (∑ t,p t*(∑ e,∑ f,((if r t e f ∧ f∈sample t then rankCredit (ed f).card*w e else 0)+(if d t e f ∧ e∈sample t then 2*w f else 0))))≤
      (∑ e,∑ f,a e f*w e*z f)+∑ e,∑ f,b e f*w e*z f := by
    rw [sum_swap]
    simp only [mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun e f => b e f*w e*z f)]
    exact add_le_add
      (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => CR e f)))
      (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => CI e f)))
  have HS (e f : E) : gainExternalRankSpend ed label w e f=a e f*w e*w f := by
    unfold gainExternalRankSpend a
    split <;> ring
  have HI (e f : E) : gainExternalIntersectionSpend ed label w e f=b f e*w f*w e := by
    unfold gainExternalIntersectionSpend b
    split <;> ring
  have HD := gain_external_budget_with_reserve ed label x hmin hx
  dsimp only at HD
  change (∑ e,∑ f,(gainExternalRankReserve ed label w e f+
    gainExternalRankSpend ed label w e f+gainExternalIntersectionSpend ed label w e f))≤_ at HD
  simp only [HS,HI,Finset.sum_add_distrib] at HD
  rw [Finset.sum_comm (f := fun e f => b f e*w f*w e)] at HD
  change (∑ t,p t*(∑ e,∑ f,((if r t e f ∧ f∈sample t then rankCredit (ed f).card*w e else 0)+(if d t e f ∧ e∈sample t then 2*w f else 0))))+
      (∑ e,∑ f,gainExternalRankReserve ed label w e f)≤
        externalCost label ed x+3*gainClipD ed Finset.univ z w
  linarith only [HA,HB,HC,HD]

#print axioms gain_external_indexed_charges_with_reserve
end
end FKS
