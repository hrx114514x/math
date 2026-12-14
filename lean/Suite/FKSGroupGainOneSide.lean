import Suite.FKSGroupGainPartitionReserve
import Suite.FKSGroupGainExternalShift

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainRobustOrdinary (ed : E→Finset V) (R : E→Prop) [DecidablePred R] (e : E) : ℝ :=
  if R e then 0 else 1/3+linearSurcharge ed e

theorem gainRobustOrdinary_nonneg (ed : E→Finset V) (R : E→Prop) [DecidablePred R]
    (e : E) (he : (ed e).Nonempty) : 0≤gainRobustOrdinary ed R e := by
  unfold gainRobustOrdinary
  split
  · exact le_rfl
  · unfold linearSurcharge
    rw [star_card_surcharge he.card_pos]
    have Hn : (1:ℝ) ≤ ((ed e).card:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt he.card_pos)
    have H := star_surcharge_nonneg Hn
    linarith only [H]

/-- Actual one-orientation clipped partition inequality, with retained
star payments as its only remaining geometric premise. Credit events
are sampled at the true joint law; no conditional independence is used. -/
theorem gain_clipped_robust_one_orientation
    (ed : E→Finset V) (label : E→E⊕E) (x : E→ℝ) (s : Finset E)
    (R : E→Prop) [DecidablePred R] (p : Finset E→ℝ)
    (r d : Finset E→E→E→Prop) (resid : Finset E→ℝ) (elastic : ℝ)
    (hmin : ∀ e,2≤(ed e).card) (hx : Feasible ed x) (hp : Law ed p)
    (hw : ∀ e,edgeMass ed x e≤marginal p e)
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
        (creditRank ed w r t e f+creditIntersection w d t e f))+resid t))+elastic) :
    let w := edgeMass ed x
    budgetSurplus ed x+(∑ e,∑ f,if 1≤overlap ed e f then gainStaticPairTerm ed w e f else 0)≤
      ((s.card:ℝ)-(∑ e,w e))/3+
      (∑ t,p t*((∑ e∈t,gainRobustOrdinary ed R e)+resid t))+
      elastic+3*gainClipD ed Finset.univ (marginal p) w := by
  classical
  dsimp only at hLocal ⊢
  let w := edgeMass ed x
  have he (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hmin e; omega)
  have Hbd := partition_budget label ed x he hx
  have Hbase := gain_robust_partition_baseline ed label x s R he hl hs
  dsimp only at Hbase
  have Hext := gain_external_actual_charges_with_reserve ed label x p r d hmin hx.1 hp.1 hw hr hd
  dsimp only at Hext
  rw [← gain_partition_reserve_exact ed label s R w he hl hs hcl]
  have Hfee : (∑ e,w e*gainRobustOrdinary ed R e)≤
      ∑ t,p t*(∑ e∈t,gainRobustOrdinary ed R e) := by
    rw [expected_additive_statistic]
    exact Finset.sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_right (hw e) (gainRobustOrdinary_nonneg ed R e (he e)))
  change internalCost label ed x≤((s.card:ℝ)-(∑ e,w e))/3+
    (∑ e,w e*gainRobustOrdinary ed R e)+_ at Hbase
  simp only [Finset.sum_add_distrib,mul_add] at hLocal Hext ⊢
  dsimp only [w] at hLocal Hext Hbase Hfee ⊢
  linarith only [Hbd,Hbase,Hext,Hfee,hLocal]

#print axioms gain_clipped_robust_one_orientation
end
end FKS
