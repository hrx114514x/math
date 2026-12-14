import Suite.FKSGroupCapacityLoads
import Suite.FKSGroupCapacityDegree

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E U P : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]

theorem CloneRefinement.project_support_marginal {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}
    (C : CloneRefinement ed cap x U P) (p : Finset P→ℝ) (hp : Law C.cloned p)
    (hm : ∀ e,marginal p e=discount (C.cloned e).card*C.weight e) (e : E) :
    (∑ j : {m : Finset P // 0<p m},if e∈j.1.image C.origin then p j.1 else 0) =
      discount (ed e).card*x e := by
  classical
  rw [positiveSupport_sum p hp.1 (fun m => if e∈m.image C.origin then p m else 0)
      (fun m hm => by simp [hm])]
  rw [← pushWeights_marginal (fun m => m.image C.origin) p e, C.project_marginal p hp e,
    ← C.weight_sum e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [hm,C.origin_rank,(Finset.mem_filter.mp hz).2]

theorem probabilitySlotUnused_support (cloned : P→Finset U) (p : Finset P→ℝ)
    (t : U) (hp : Law cloned p) :
    (∑ j : {m : Finset P // 0<p m},if t∉j.1.biUnion cloned then p j.1 else 0) =
      1-probabilitySlotUsed cloned p t := by
  classical
  rw [positiveSupport_sum p hp.1 (fun m => if t∉m.biUnion cloned then p m else 0)
    (fun m hm => by simp [hm]),probabilitySlotUnused_eq cloned p _ hp.2.1]

#print axioms CloneRefinement.project_support_marginal
#print axioms probabilitySlotUnused_support
end
end FKS
