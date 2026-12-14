import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def linkIndicator (edges : E → Finset V) (e f : E) : ℝ :=
  if (edges e ∩ edges f).Nonempty then 1 else 0

def linkNumber (edges : E → Finset V) (s t : Finset E) : ℝ :=
  ∑ e ∈ s, ∑ f ∈ t, linkIndicator edges e f

def marginalSurplus (edges : E → Finset V) (z : E → ℝ) : ℝ :=
  (∑ e, ∑ f, z e * z f * linkIndicator edges e f) - ∑ e, z e

/-- Section 6's exact final expectation, before proving the component bound.
The two matching copies are sampled independently from the same law. -/
theorem expected_component_budget (edges : E → Finset V)
    (p : Finset E → ℝ) (hp : Law edges p) :
    (∑ s : Finset E, ∑ t : Finset E, p s * p t *
      (2 * linkNumber edges s t - (s.card : ℝ) - (t.card : ℝ))) =
      2 * marginalSurplus edges (marginal p) := by
  have hs : (∑ s : Finset E, ∑ t : Finset E, p s * p t * (s.card : ℝ)) =
      ∑ e, marginal p e := by
    rw [← expected_card]
    apply Finset.sum_congr rfl
    intro s _
    calc
      _ = (∑ t : Finset E, p t) * (p s * (s.card : ℝ)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [hp.2.1,one_mul]
  have ht : (∑ s : Finset E, ∑ t : Finset E, p s * p t * (t.card : ℝ)) =
      ∑ e, marginal p e := by
    rw [← hs, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hl := expected_independent_links p p (linkIndicator edges)
  change (∑ s : Finset E, ∑ t : Finset E, p s * p t * linkNumber edges s t) = _ at hl
  simp only [mul_sub, Finset.sum_sub_distrib]
  have htwo : (∑ s : Finset E, ∑ t : Finset E, p s * p t * (2 * linkNumber edges s t)) =
      2 * ∑ s : Finset E, ∑ t : Finset E, p s * p t * linkNumber edges s t := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [htwo, hl, hs, ht, marginalSurplus]
  ring

theorem budgetSurplus_eq_marginalSurplus (edges : E → Finset V) (x : E → ℝ) :
    budgetSurplus edges x = marginalSurplus edges (edgeMass edges x) := by
  unfold budgetSurplus marginalSurplus
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  unfold meetingTerm linkIndicator
  split <;> simp_all

end
end FKS
