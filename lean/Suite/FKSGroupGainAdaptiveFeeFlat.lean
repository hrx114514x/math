import Suite.FKSGroupGainAdaptiveFlat

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

/-- All charged removals use disjoint original leaf-label sets. Thus
the total removal fee is bounded by one global sum over deleted
high labels, even when the activation event depends on the sample. -/
theorem RetainedStarCatalogue.gain_adaptive_removal_fee_flat
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (active : C→Prop)
    (w : E→ℝ) (hw : ∀ e,0≤w e) :
    (∑ j : {c : C // c∈B.stars},if active j.1 then
      ∑ e∈B.gainStarDrop j keep,26*w e.1 else 0)≤
      ∑ e,if ¬keep e then 26*w e else 0 := by
  classical
  have HE (j : {c : C // c∈B.stars}) :
      (∑ e∈B.gainStarDrop j keep,26*w e.1)=
      ∑ e∈(B.star j).two,(fun f => if ¬keep f then 26*w f else 0) e.1 := by
    unfold RetainedStarCatalogue.gainStarDrop
    rw [Finset.sum_filter]
  simp_rw [HE]
  rw [B.all_leaves_flat active (fun f => if ¬keep f then 26*w f else 0)]
  apply Finset.sum_le_sum
  intro e _
  by_cases hh : ¬keep e <;> by_cases ha : B.isLeaf e ∧ active (label e) <;>
    simp [hh,ha,hw e]

#print axioms RetainedStarCatalogue.gain_adaptive_removal_fee_flat
end
end FKS
