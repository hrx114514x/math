import Suite.FKSRetainBudgetAccounting
import Suite.FKSStarTwoThree

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]

theorem label_sum_subtype (label : E → C) (c : C) (f : E → ℝ) :
    (∑ e : {e : E // label e = c}, f e.1) =
      ∑ e ∈ Finset.univ.filter (fun e => label e = c), f e :=
  (Finset.sum_subtype _ (by simp) f).symm

/-- Forgetting edges outside a fixed clique preserves all fractional
capacities, with the exact mass and cost inherited under restriction. -/
theorem feasible_label_subtype (ed : E → Finset V) (x : E → ℝ)
    (label : E → C) (c : C) (hx : Feasible ed x) :
    Feasible (fun e : {e : E // label e = c} => ed e.1) (fun e => x e.1) := by
  classical
  refine ⟨fun e => hx.1 e.1,fun v => ?_⟩
  simp only [Finset.sum_filter]
  rw [label_sum_subtype label c (fun e => if v ∈ ed e then x e else 0)]
  simp only [Finset.sum_filter]
  have H := hx.2 v
  simp only [Finset.sum_filter] at H
  apply le_trans _ H
  apply Finset.sum_le_sum
  intro e _
  by_cases hv : v ∈ ed e <;> by_cases hc : label e = c <;>
    simp [hv,hc,hx.1 e]

theorem clique_mass_label_subtype (ed : E → Finset V) (x : E → ℝ)
    (label : E → C) (c : C) :
    (∑ e : {e : E // label e = c}, edgeMass (fun e => ed e.1) (fun e => x e.1) e) =
      cliqueMass label (edgeMass ed x) c := by
  classical
  unfold cliqueMass
  change (∑ e : {e : E // label e = c}, edgeMass ed x e.1) = _
  rw [label_sum_subtype]

theorem ordered_cost_label_subtype (ed : E → Finset V) (x : E → ℝ)
    (label : E → C) (c : C) :
    cliqueCost (fun e : {e : E // label e = c} => ed e.1) (fun e => x e.1) =
      orderedPartCost ed x label c := by
  classical
  unfold cliqueCost internalCost orderedPartCost linearSurcharge
  simp only [if_true]
  have h₁ :
      (∑ e : {e : E // label e = c},
          (((ed e.1).card : ℝ) * discount (ed e.1).card - 1) * edgeMass ed x e.1) =
        ∑ e : E, if label e = c then
        (((ed e).card : ℝ) * discount (ed e).card - 1) * edgeMass ed x e else 0 := by
    rw [label_sum_subtype label c (fun e =>
      (((ed e).card : ℝ) * discount (ed e).card - 1) * edgeMass ed x e), Finset.sum_filter]
  have hrow (e : E) :
      (∑ f : {f : E // label f = c}, (meetingTerm ed x e f.1 - overlapTerm ed x e f.1)) =
        ∑ f : E, if label f = c then meetingTerm ed x e f - overlapTerm ed x e f else 0 := by
    rw [label_sum_subtype label c (fun f => meetingTerm ed x e f - overlapTerm ed x e f),
      Finset.sum_filter]
  have h₂ :
      (∑ e : {e : E // label e = c}, ∑ f : {f : E // label f = c},
        (meetingTerm ed x e.1 f.1 - overlapTerm ed x e.1 f.1)) =
      ∑ e : E, ∑ f : E, if label e = c ∧ label f = c then
        meetingTerm ed x e f - overlapTerm ed x e f else 0 := by
    simp_rw [hrow]
    rw [label_sum_subtype label c (fun e => ∑ f : E,
      if label f = c then meetingTerm ed x e f - overlapTerm ed x e f else 0),
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : label e = c <;> simp [H]
  exact congrArg₂ (· + ·) h₁ h₂

#print axioms feasible_label_subtype
#print axioms clique_mass_label_subtype
#print axioms ordered_cost_label_subtype
end
end FKS
