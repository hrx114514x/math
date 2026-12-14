import Suite.FKSPartitionRetained
import Suite.FKSActiveStar

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem BlockerAssignment.retained_of_label
    {edges : E → Finset V} {h : E → ℝ} {s : Finset E}
    (a : BlockerAssignment edges h s) (c : E → Option V) (e f : E)
    (H : a.partLabel c e = Sum.inl f) : a.retained c e ∧ a.pivot e = f := by
  classical
  by_cases hr : a.retained c e <;> simp [BlockerAssignment.partLabel,hr] at H
  exact ⟨hr,H⟩

/-- The actual retained two-edge has a unique coverer in the activated
component, and its sole full incoming blocker is this covering edge. -/
theorem BlockerAssignment.label_active_leaf_cover
    {edges : E → Finset V} {h : E → ℝ} {s : Finset E}
    (assignment : BlockerAssignment edges h s) (c : E → Option V)
    (t a b : Finset E) (e f : E) (center leaf : V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hasa : a.biUnion (blockers edges t) ⊆ b)
    (hbsb : b.biUnion (blockers edges s) ⊆ a)
    (hf : f ∈ a) (hre : assignment.partLabel c e = Sum.inl f)
    (he : edges e = {center, leaf}) (hmiss : ∀ j ∈ t, center ∉ edges j) :
    ∃! g, (g ∈ b ∧ leaf ∈ edges g) ∧ blockers edges t e = {g} ∧
      h f/2 ≤ h e ∧ h e ≤ h g ∧
      (∀ r ∈ blockers edges s e, r ≠ f → h r+h f/2 ≤ h e) := by
  obtain ⟨hre,hpivot⟩ := assignment.retained_of_label c e f hre
  have hweak : 2 * loss edges s h e ≤ h f := by
    rw [← hpivot]
    rcases hre with H | ⟨H,_⟩
    · exact H.le
    · exact H.le
  have hblock : f ∈ blockers edges s e := by simpa only [hpivot] using assignment.mem e
  have hm := closed_component_swap edges h s t a b hedge (fun z => (hh z).le)
    hs ht ha hb hasa hbsb
  obtain ⟨g, hgb, hgl, hbl, h1, h2, h3⟩ :=
    active_star_cover edges h s t a b f e center leaf hedge (fun j => (hh j).le)
    ht hb hm hf hblock (hh f) hweak he hmiss
  refine ⟨g, ⟨⟨hgb,hgl⟩,hbl,h1,h2,h3⟩, fun j hj => ?_⟩
  by_contra H
  exact Finset.disjoint_left.mp (ht.1 j (hb hj.1.1) g (hb hgb) H) hj.1.2 hgl

#print axioms BlockerAssignment.label_active_leaf_cover
end
end FKS
