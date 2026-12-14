import Suite.FKSGroupCapacitySupport

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- Discard zero-mass clone labels without changing the origin
weights, physical clone capacities, or same-origin exclusion. -/
def CloneRefinement.positiveSubrefinement (C : CloneRefinement ed cap x U P) :
    let P' := {p // 0<C.weight p}
    CloneRefinement ed cap x U P' := by
  classical
  refine {
    vertex := C.vertex
    origin := fun p => C.origin p.1
    cloned := fun p => C.cloned p.1
    weight := fun p => C.weight p.1
    cap_slots := C.cap_slots
    origin_proj := fun p => C.origin_proj p.1
    origin_rank := fun p => C.origin_rank p.1
    origin_unsplit := fun p q => C.origin_unsplit p.1 q.1
    weight_feasible := ⟨fun p => p.2.le,fun u => ?_⟩
    weight_sum := fun e => ?_
  }
  · simp only [Finset.sum_filter]
    rw [positiveSupport_sum C.weight C.weight_feasible.1
      (fun p => if u∈C.cloned p then C.weight p else 0) (fun p h => by simp [h])]
    simpa only [Finset.sum_filter] using C.weight_feasible.2 u
  · simp only [Finset.sum_filter]
    rw [positiveSupport_sum C.weight C.weight_feasible.1
      (fun p => if C.origin p=e then C.weight p else 0) (fun p h => by simp [h])]
    simpa only [Finset.sum_filter] using C.weight_sum e

theorem CloneRefinement.positiveSubrefinement_weight_pos (C : CloneRefinement ed cap x U P) :
    ∀ p,0<C.positiveSubrefinement.weight p := fun p => p.2

#print axioms CloneRefinement.positiveSubrefinement
end
end FKS
