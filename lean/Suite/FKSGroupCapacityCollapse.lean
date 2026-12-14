import Suite.FKSGroupCapacityPlaneBudget

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- If all positive pieces of each origin have one shape, collapse
them to the original labels. No capacity or fractional mass changes. -/
theorem CloneRefinement.collapse_same_shape (C : CloneRefinement ed cap x U P)
    (hx : ∀ e,0<x e) (hne : ∀ e,(ed e).Nonempty)
    (hshape : ∀ p q,C.origin p=C.origin q→C.cloned p=C.cloned q) :
    ∃ D : CloneRefinement ed cap x U E,
      D.vertex=C.vertex ∧ D.origin=id ∧ D.weight=x ∧
      ∀ p,D.cloned (C.origin p)=C.cloned p := by
  classical
  have HR (e : E) : ∃ p,C.origin p=e := C.origin_surjective_on_positive e (hx e)
  choose rep hr using HR
  let el (e : E) := C.cloned (rep e)
  have HEL (p : P) : el (C.origin p)=C.cloned p := hshape _ _ (hr (C.origin p))
  have hfeas : Feasible el x := by
    refine ⟨fun e => (hx e).le,fun v => ?_⟩
    have HE : (∑ e,if v∈el e then x e else 0) =
        ∑ p,if v∈C.cloned p then C.weight p else 0 := by
      have HM : ∀ p∈(Finset.univ : Finset P), C.origin p∈(Finset.univ : Finset E) :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to HM (fun p => if v∈C.cloned p then C.weight p else 0)]
      apply Finset.sum_congr rfl
      intro e _
      rw [← C.weight_sum e]
      by_cases H : v∈el e
      · rw [if_pos H]
        apply Finset.sum_congr rfl
        intro p hp
        have HQ := (Finset.mem_filter.mp hp).2
        have H' : v∈C.cloned p := by rw [← HEL p,HQ]; exact H
        rw [if_pos H']
      · rw [if_neg H]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        have HQ := (Finset.mem_filter.mp hp).2
        have H' : v∉C.cloned p := by rw [← HEL p,HQ]; exact H
        rw [if_neg H']
    rw [Finset.sum_filter,HE]
    simpa only [Finset.sum_filter] using C.weight_feasible.2 v
  let D : CloneRefinement ed cap x U E := {
    vertex := C.vertex
    origin := id
    cloned := el
    weight := x
    cap_slots := C.cap_slots
    origin_proj := fun e => (C.origin_proj (rep e)).trans (congrArg ed (hr e))
    origin_rank := fun e => (C.origin_rank (rep e)).trans (congrArg (fun e => (ed e).card) (hr e))
    origin_unsplit := fun e f H => by
      change e=f at H
      subst f
      intro hd
      have he : (el e).Nonempty := by
        apply Finset.card_pos.mp
        change 0<(C.cloned (rep e)).card
        rw [C.origin_rank,hr]
        exact (hne e).card_pos
      obtain ⟨u,hu⟩ := he
      exact (Finset.disjoint_left.mp hd) hu hu
    weight_feasible := hfeas
    weight_sum := fun e => by
      simp [Finset.sum_filter]
  }
  exact ⟨D,rfl,rfl,rfl,HEL⟩

#print axioms CloneRefinement.collapse_same_shape
end
end FKS
