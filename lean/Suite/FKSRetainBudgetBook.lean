import Suite.FKSRetainBudgetCenter
import Suite.FKSRetainBudgetExpected

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

/-- Each paid star is a genuine finite subtype of the retained partition.
Retained parts without positive deficit require no choice of a center. -/
def BlockerAssignment.starLabels (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) : Finset E :=
  open Classical in s.filter (fun f => 0 < a.retainedDeficit c x f)

theorem BlockerAssignment.positive_parts_are_stars
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight ed h s)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hinj : Function.Injective ed)
    (f : E) (hf : f ∈ a.starLabels c x) :
    Nonempty (ActualStarPartition (fun e : {e : E // a.partLabel c e = Sum.inl f} => ed e.1)) := by
  classical
  let F := {e : E // a.partLabel c e = Sum.inl f}
  let ed' (e : F) := ed e.1
  let x' (e : F) := x e.1
  have hx' : Feasible ed' x' := feasible_label_subtype ed x _ _ hx
  have hcl' (e j : F) : (ed' e ∩ ed' j).Nonempty :=
    a.retained_partition c he hh hs _ _ (e.2.trans j.2.symm)
  have hinj' : Function.Injective ed' := fun _ _ H => Subtype.ext (hinj H)
  have HA := actual_clique_baseline_or_star ed' x' hx' hcl' (fun e => hmin e.1) hinj'
  rcases HA with HB | Hstar
  · have HC : cliqueCost ed' x' = orderedPartCost ed x (a.partLabel c) (Sum.inl f) :=
      ordered_cost_label_subtype ed x _ _
    have HM : (∑ e, edgeMass ed' x' e) = cliqueMass (a.partLabel c) (edgeMass ed x) (Sum.inl f) :=
      clique_mass_label_subtype ed x _ _
    rw [HC,HM] at HB
    have HF : 0 < a.retainedDeficit c x f := (Finset.mem_filter.mp hf).2
    unfold BlockerAssignment.retainedDeficit at HF
    exact False.elim ((not_lt_of_ge (sub_nonpos.mpr HB)) HF)
  · exact Hstar

theorem BlockerAssignment.drop_nonpositive_parts
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) :
    (∑ f ∈ s, a.retainedDeficit c x f) ≤ ∑ f ∈ a.starLabels c x, a.retainedDeficit c x f := by
  classical
  have H := Finset.sum_filter_add_sum_filter_not (s := s)
    (p := fun f => 0 < a.retainedDeficit c x f) (f := fun f => a.retainedDeficit c x f)
  have Hz : (∑ f ∈ s.filter (fun f => ¬ 0 < a.retainedDeficit c x f), a.retainedDeficit c x f) ≤ 0 :=
    Finset.sum_nonpos (fun f hf => le_of_not_gt (Finset.mem_filter.mp hf).2)
  unfold BlockerAssignment.starLabels
  linarith only [H,Hz]

#print axioms BlockerAssignment.positive_parts_are_stars
#print axioms BlockerAssignment.drop_nonpositive_parts
end
end FKS
