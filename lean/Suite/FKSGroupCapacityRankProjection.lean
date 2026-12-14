import Suite.FKSGroupCapacitySupport

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E U P : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]

theorem CloneRefinement.project_support_rank_marginal {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}
    (g : ℕ→ℝ) (C : CloneRefinement ed cap x U P) (p : Finset P→ℝ) (hp : Law C.cloned p)
    (hm : ∀ e,marginal p e=g (C.cloned e).card*C.weight e) (e : E) :
    (∑ j : {m : Finset P // 0<p m},if e∈j.1.image C.origin then p j.1 else 0) =
      g (ed e).card*x e := by
  classical
  rw [positiveSupport_sum p hp.1 (fun m => if e∈m.image C.origin then p m else 0)
      (fun m hm => by simp [hm])]
  rw [← pushWeights_marginal (fun m => m.image C.origin) p e, C.project_marginal p hp e,
    ← C.weight_sum e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [hm,C.origin_rank,(Finset.mem_filter.mp hz).2]

#print axioms CloneRefinement.project_support_rank_marginal
end
end FKS
