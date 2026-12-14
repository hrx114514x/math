import Suite.FKSGroupCapacityPositiveRefine
import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

theorem CloneRefinement.projected_price_exact (C : CloneRefinement ed cap x U P)
    (h : E→ℝ) (m : Finset P) (hm : Matching C.cloned m) :
    capacityPrice h (m.image C.origin)=capacityPrice (fun p => h (C.origin p)) m := by
  unfold capacityPrice
  exact Finset.sum_image (C.origin_injOn m hm)

theorem CloneRefinement.lift_fractional_price_exact (C : CloneRefinement ed cap x U P) (h : E→ℝ) :
    (∑ p,h (C.origin p)*(discount (C.cloned p).card*C.weight p)) =
      ∑ e,h e*(discount (ed e).card*x e) := by
  classical
  have Hmap : ∀ p∈(Finset.univ : Finset P), C.origin p∈(Finset.univ : Finset E) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to Hmap
    (fun p => h (C.origin p)*(discount (C.cloned p).card*C.weight p))]
  apply Finset.sum_congr rfl
  intro e _
  rw [← C.weight_sum e,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [C.origin_rank,(Finset.mem_filter.mp hp).2]

/-- An actual equality at an integer-capacity fractional point lifts
to an equality for the unit-clone problem under the original prices. -/
theorem CloneRefinement.lift_support_price (C : CloneRefinement ed cap x U P)
    (h : E→ℝ) (hs : SupportsCapacityPrice ed cap h (fun e => discount (ed e).card*x e)) :
    ∀ m, Matching C.cloned m →
      capacityPrice (fun p => h (C.origin p)) m≤
        ∑ p,h (C.origin p)*(discount (C.cloned p).card*C.weight p) := by
  intro m hm
  rw [← C.projected_price_exact h m hm,C.lift_fractional_price_exact]
  exact hs _ (C.project_capacity_matching m hm)

#print axioms CloneRefinement.lift_support_price
end
end FKS
