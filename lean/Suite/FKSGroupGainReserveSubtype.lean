import Suite.FKSGroupGainPartitionReserve
import Suite.FKSRetainBudgetSubtype

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq C] [Fintype C]

/-- Exact transfer of the complete reserved clique deficit to the
literal subtype of one labelled part. -/
theorem gain_reserved_cost_label_subtype (ed : E→Finset V) (x : E→ℝ)
    (label : E→C) (c : C) :
    gainReservedCliqueCost (fun e : {e // label e=c} => ed e.1) (fun e => x e.1) =
      orderedPartCost ed x label c+gainOrderedPartReserve ed label (edgeMass ed x) c := by
  classical
  unfold gainReservedCliqueCost
  rw [ordered_cost_label_subtype]
  congr 1
  unfold gainInternalReserve gainOrderedPartReserve
  let a (e f : E) := gainStaticPairTerm ed (edgeMass ed x) e f
  have hrow (e : E) :
      (∑ f : {f : E // label f=c},a e f.1) =
        ∑ f : E,if label f=c then a e f else 0 := by
    rw [label_sum_subtype label c (a e),Finset.sum_filter]
  have H : (∑ e : {e : E // label e=c},∑ f : {f : E // label f=c},a e.1 f.1)=
      ∑ e,∑ f,if label e=c ∧ label f=c then a e f else 0 := by
    simp_rw [hrow]
    rw [label_sum_subtype label c (fun e => ∑ f : E,if label f=c then a e f else 0),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : label e=c <;> simp [he]
  apply Eq.trans _ H
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  unfold a gainStaticPairTerm
  change (_/2)*edgeMass ed x e.1*edgeMass ed x f.1=_
  ring

#print axioms gain_reserved_cost_label_subtype
end
end FKS
