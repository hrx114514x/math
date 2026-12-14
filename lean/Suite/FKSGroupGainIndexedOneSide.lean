import Suite.FKSGroupGainPartitionReserve
import Suite.FKSGroupGainIndexedExternal
import Suite.FKSGroupGainOneSide

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E I : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [Fintype I]

/-- Actual one-orientation clipped partition inequality, with retained
star payments as its only remaining geometric premise. Credit events
are sampled at the true joint law; no conditional independence is used. -/
theorem gain_clipped_indexed_one_orientation
    (ed : E→Finset V) (label : E→E⊕E) (x : E→ℝ) (s : Finset E)
    (R : E→Prop) [DecidablePred R] (sample : I→Finset E) (p : I→ℝ)
    (r d : I→E→E→Prop) (resid : I→ℝ) (elastic : ℝ)
    (hmin : ∀ e,2≤(ed e).card) (hx : Feasible ed x) (hp : ∀ i,0≤p i)
    (hw : ∀ e,edgeMass ed x e≤marginal (pushWeights sample p) e)
    (hl : ∀ e,R e→∃ f∈s,label e=Sum.inl f)
    (hs : ∀ e,¬R e→label e=Sum.inr e)
    (hcl : CliquePartition ed label)
    (hr : ∀ t e f,r t e f→mixedExternalBudget ed label e f)
    (hd : ∀ t e f,d t e f→mixedExternalBudget ed label e f ∧ 2≤overlap ed e f)
    (hLocal :
      let w := edgeMass ed x
      (∑ f∈s,(orderedPartCost ed x label (Sum.inl f)-
        (1-cliqueMass label w (Sum.inl f))/3+gainOrderedPartReserve ed label w (Sum.inl f)))≤
      (∑ t,p t*((∑ e,∑ f,
        ((if r t e f ∧ f∈sample t then rankCredit (ed f).card*w e else 0)+(if d t e f ∧ e∈sample t then 2*w f else 0)))+resid t))+elastic) :
    let w := edgeMass ed x
    budgetSurplus ed x+(∑ e,∑ f,if 1≤overlap ed e f then gainStaticPairTerm ed w e f else 0)≤
      ((s.card:ℝ)-(∑ e,w e))/3+
      (∑ t,p t*((∑ e∈sample t,gainRobustOrdinary ed R e)+resid t))+
      elastic+3*gainClipD ed Finset.univ (marginal (pushWeights sample p)) w := by
  classical
  dsimp only at hLocal ⊢
  let w := edgeMass ed x
  have he (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hmin e; omega)
  have Hbd := partition_budget label ed x he hx
  have Hbase := gain_robust_partition_baseline ed label x s R he hl hs
  dsimp only at Hbase
  have Hext := gain_external_indexed_charges_with_reserve ed label x sample p r d hmin hx.1 hp hw hr hd
  dsimp only at Hext
  rw [← gain_partition_reserve_exact ed label s R w he hl hs hcl]
  have Hfee : (∑ e,w e*gainRobustOrdinary ed R e)≤
      ∑ t,p t*(∑ e∈sample t,gainRobustOrdinary ed R e) := by
    have HO := gain_pushWeights_expectation sample p (fun m => ∑ e∈m,gainRobustOrdinary ed R e)
    rw [← HO,expected_additive_statistic]
    exact Finset.sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_right (hw e) (gainRobustOrdinary_nonneg ed R e (he e)))
  change internalCost label ed x≤((s.card:ℝ)-(∑ e,w e))/3+
    (∑ e,w e*gainRobustOrdinary ed R e)+_ at Hbase
  simp only [Finset.sum_add_distrib,mul_add] at hLocal Hext ⊢
  dsimp only [w] at hLocal Hext Hbase Hfee ⊢
  linarith only [Hbd,Hbase,Hext,Hfee,hLocal]

#print axioms gain_clipped_indexed_one_orientation
end
end FKS
