import Suite.FKSEqualityBoundaryComponents
import Suite.FKSEqualityTieAverageGap
import Suite.FKSEqualityActualGap
import Suite.FKSEqualityGlobalGap
import Suite.FKSEqualityAllRetained

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V}

def EqualityBoundaryLaw.gapMean (d : EqualityBoundaryLaw ed)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) : ℝ := open Classical in
  if hs : 0 < d.law s then (d.assignment he s hs).meanGap d.x else 0

theorem EqualityBoundaryLaw.one_sided_actual_gap (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s) :
    budgetSurplus ed d.x + d.gapMean he s ≤ ((s.card:ℝ)-∑ e, edgeMass ed d.x e)/3 +
      (∑ t, d.law t*d.fee he s t) + ∑ t, d.law t*d.residualMean v₀ he s t := by
  classical
  let A := d.assignment he s hs
  have H := A.average_over_actual_ties_gap d.x (∑ e, edgeMass ed d.x e)
    (budgetSurplus ed d.x) 1 d.law (d.sampleResidual v₀ he s hs)
    (fun e => (by decide : 1 ≤ 2).trans (d.no_singleton e))
    (fun c _ => A.actual_partition_gap c d.x v₀ d.law 1 one_pos le_rfl he
      d.extreme.1 d.weight_pos (d.maximizing s hs) d.no_singleton
      d.support_no_parallel d.law_valid.1 d.law_valid.2.1
      (fun e => by rw [one_mul, d.marginals_exact])
      d.maximizing (d.cover v₀ he s hs c) (d.cover_spec v₀ he s hs c))
  simpa only [EqualityBoundaryLaw.gapMean,EqualityBoundaryLaw.fee,
    EqualityBoundaryLaw.residualMean,dif_pos hs,div_one] using H

theorem EqualityBoundaryLaw.all_actual_ties_retained (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (hc : c ∈ (d.assignment he s hs).allTieChoices) (e : E) :
    (d.assignment he s hs).retained c e := by
  classical
  have hn (t : Finset E) : 0 ≤ d.gapMean he t := by
    unfold EqualityBoundaryLaw.gapMean
    split
    · exact (d.assignment he t ‹0 < d.law t›).meanGap_nonneg _
        (fun e => (by decide : 1 ≤ 2).trans (d.no_singleton e))
    · exact le_rfl
  have H := boundary_gap_zero ed d.x d.law (d.fee he) (d.residualMean v₀ he)
    (d.gapMean he) d.law_valid.1 d.law_valid.2.1 d.marginals_exact hn
    (d.one_sided_actual_gap v₀ he) (fun s t => d.pair_actual_mean v₀ he s t) s hs
  simp only [EqualityBoundaryLaw.gapMean,dif_pos hs] at H
  exact (d.assignment he s hs).zero_meanGap_implies_all_retained
    d.x d.no_singleton d.fractional_pos H c hc e

/-- The actual tie law on an unscaled boundary point yields mass-one
    cliques, for every supported first matching and every allowed tie. -/
theorem EqualityBoundaryLaw.retained_cliques_exact (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (hc : c ∈ (d.assignment he s hs).allTieChoices) (f : E) (hf : f ∈ s) :
    cliqueMass ((d.assignment he s hs).partLabel c) (edgeMass ed d.x) (.inl f) = 1 := by
  rw [← show marginal d.law = edgeMass ed d.x from funext d.marginals_exact]
  exact law_retained_cliques_saturate ed d.w d.law he d.weight_pos d.law_valid
    d.maximizing (d.assignment he) (d.all_actual_ties_retained v₀ he) s hs c hc f hf

#print axioms EqualityBoundaryLaw.all_actual_ties_retained
#print axioms EqualityBoundaryLaw.retained_cliques_exact
end
end FKS
