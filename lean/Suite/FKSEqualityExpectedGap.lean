import Suite.FKSEqualityGapLaw
import Suite.FKSRetainBudgetExpected

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

/-- The original expected partition bound with the formerly discarded
singleton saving retained, before the tie-average. -/
theorem BlockerAssignment.one_partition_expected_gap
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ)
    (p : Finset E → ℝ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (hp : ∀ t, 0 ≤ p t)
    (hz : ∀ e, marginal p e = α*edgeMass ed x e)
    (D : RetainedCreditData ed (a.partLabel c)) (resid : Finset E → ℝ)
    (hres :
      ∑ f ∈ s, a.retainedDeficit c x f ≤
        ∑ t, p t * ((∑ e, ∑ f, (creditRank ed (edgeMass ed x) D.rankEvent t e f +
            creditIntersection (edgeMass ed x) D.intersectionEvent t e f)) + resid t)) :
    budgetSurplus ed x + a.partitionGap c x ≤ ((s.card : ℝ) - ∑ e, edgeMass ed x e)/3 +
      (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/α + ∑ t, p t * resid t := by
  let label := a.partLabel c
  let y := edgeMass ed x
  let C (t : Finset E) := ∑ e, ∑ f, (creditRank ed y D.rankEvent t e f +
    creditIntersection y D.intersectionEvent t e f)
  have hmin (e : E) : 1 ≤ (ed e).card := Finset.card_pos.mpr (he e)
  have hy (e : E) : 0 ≤ y e := mul_nonneg
    (div_nonneg zero_le_one (rankFactor_pos (hmin e)).le) (hx.1 e)
  have hbd := partition_budget label ed x he hx
  have hbase := a.partition_baseline_with_gap c x he
  change internalCost label ed x = ((s.card:ℝ) - ∑ e, y e)/3 +
    (∑ e, y e * a.retainedOrdinary c e) + (∑ f ∈ s, a.retainedDeficit c x f) -
      a.partitionGap c x at hbase
  have hcredit : (∑ t, p t * C t) ≤ externalCost label ed x :=
    retained_cluster_credits_paid D (a.retained_partition c he hh hs) x p hmin hx.1 hp (fun e =>
      (hz e).le.trans (by
        calc
          α * edgeMass ed x e ≤ 1 * edgeMass ed x e := mul_le_mul_of_nonneg_right ha' (hy e)
          _ = _ := one_mul _))
  change ∑ f ∈ s, a.retainedDeficit c x f ≤ ∑ t, p t * (C t + resid t) at hres
  simp only [mul_add,Finset.sum_add_distrib] at hres
  have hfee : (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/α =
      ∑ e, y e * a.retainedOrdinary c e := by
    rw [expected_additive_statistic]
    simp_rw [hz, mul_assoc]
    rw [← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ ha.ne']
  rw [hfee]
  linarith only [hbd,hbase,hcredit,hres]

#print axioms BlockerAssignment.one_partition_expected_gap
end
end FKS
