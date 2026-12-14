import Suite.FKSRetainBudgetCriticalAccount
import Suite.FKSRetainBudgetTieAverage
import Suite.FKSRetainBudgetGlobal

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V}

def CriticalDistribution.assignment (d : CriticalDistribution ed)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s) : BlockerAssignment ed d.w s :=
  chooseBlockerAssignment ed d.w s he d.weight_pos (d.maximizing s hs)

def CriticalDistribution.catalogue (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) :
    RetainedStarCatalogue ed ((d.assignment he s hs).partLabel c) :=
  (d.assignment he s hs).starCatalogue c d.x v₀ d.weight_pos (d.maximizing s hs) he
    d.extreme.1 d.no_singleton (critical_support_no_parallel ed d)

theorem CriticalDistribution.cover_exists (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) (ht : 0 < d.law t) :
    let B := d.catalogue v₀ he s hs c
    ∃ cover : E → E, ∀ e, B.isLeaf e → B.creditData.active t ((d.assignment he s hs).partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e) := by
  let A := d.assignment he s hs
  let B := d.catalogue v₀ he s hs c
  exact A.catalogue_cover_function c B t d.weight_pos (d.maximizing s hs) (d.maximizing t ht) he
    (A.catalogue_star_pivots c d.x v₀ d.weight_pos (d.maximizing s hs) he
      d.extreme.1 d.no_singleton (critical_support_no_parallel ed d))

def CriticalDistribution.cover (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) : E → E := open Classical in
  if ht : 0 < d.law t then (d.cover_exists v₀ he s hs c t ht).choose else id

theorem CriticalDistribution.cover_spec (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) (ht : 0 < d.law t) (e : E)
    (hLeaf : (d.catalogue v₀ he s hs c).isLeaf e)
    (hActive : (d.catalogue v₀ he s hs c).creditData.active t ((d.assignment he s hs).partLabel c e)) :
    d.cover v₀ he s hs c t e ∈ t ∧
      (d.catalogue v₀ he s hs c).leaf e ∈ ed (d.cover v₀ he s hs c t e) := by
  classical
  unfold CriticalDistribution.cover
  rw [dif_pos ht]
  exact (d.cover_exists v₀ he s hs c t ht).choose_spec e hLeaf hActive

def CriticalDistribution.sampleResidual (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) : ℝ :=
  (d.catalogue v₀ he s hs c).totalResidual (fun t e => (ed (d.cover v₀ he s hs c t e)).card) t

def CriticalDistribution.fee (d : CriticalDistribution ed)
    (he : ∀ e, (ed e).Nonempty) (s t : Finset E) : ℝ := open Classical in
  if hs : 0 < d.law s then ∑ e ∈ t, ordinaryChoiceMean (d.assignment he s hs) e else 0

def CriticalDistribution.residualMean (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s t : Finset E) : ℝ := open Classical in
  if hs : 0 < d.law s then
    (d.assignment he s hs).tieResidualMean (d.sampleResidual v₀ he s hs) t else 0

theorem CriticalDistribution.residualMean_nonneg (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s t : Finset E) : 0 ≤ d.residualMean v₀ he s t := by
  unfold CriticalDistribution.residualMean
  split
  · rename_i hs
    exact (d.assignment he s hs).tieResidualMean_nonneg _ (fun c t' =>
      (d.catalogue v₀ he s hs c).totalResidual_nonneg _ t') t
  · exact le_rfl

/-- Actual one-sided unconditional-accounting input, without assumed
star losses, covering selections, tie law, or partition admissibility. -/
theorem CriticalDistribution.one_sided_actual_mean (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s) :
    budgetSurplus ed d.x ≤ ((s.card:ℝ)-∑ e, edgeMass ed d.x e)/3 +
      (∑ t, d.law t*d.fee he s t)/d.t + ∑ t, d.law t*d.residualMean v₀ he s t := by
  classical
  let A := d.assignment he s hs
  have H := A.average_over_actual_ties (∑ e, edgeMass ed d.x e) (budgetSurplus ed d.x) d.t d.law
    (d.sampleResidual v₀ he s hs) (fun e => (by decide : 1 ≤ 2).trans (d.no_singleton e))
    (fun c _ => A.actual_partition_account c d.x v₀ d.law d.t d.t_pos d.t_lt_one.le he
      d.extreme.1 d.weight_pos (d.maximizing s hs) d.no_singleton
      (critical_support_no_parallel ed d) d.law_valid.1 d.law_valid.2.1 d.marginals_exact
      d.maximizing (d.cover v₀ he s hs c) (d.cover_spec v₀ he s hs c))
  simp only [CriticalDistribution.fee,CriticalDistribution.residualMean,dif_pos hs]
  exact H

theorem CriticalDistribution.actual_means_imply_comparison (d : CriticalDistribution ed)
    (v₀ : V) (he : ∀ e, (ed e).Nonempty)
    (hcmp : ∀ s t, 0 < d.law s → 0 < d.law t →
      d.fee he s t+d.fee he t s+d.residualMean v₀ he s t+d.residualMean v₀ he t s ≤ netLinkBudget ed s t) :
    2*d.t*closedSurplus ed (discountMap ed d.x) ≤
      ∑ s : Finset E, ∑ t : Finset E, d.law s*d.law t*netLinkBudget ed s t :=
  critical_compare_from_conditional ed d _ _ (d.residualMean_nonneg v₀ he)
    (d.one_sided_actual_mean v₀ he) hcmp

#print axioms CriticalDistribution.one_sided_actual_mean
#print axioms CriticalDistribution.actual_means_imply_comparison
end
end FKS
