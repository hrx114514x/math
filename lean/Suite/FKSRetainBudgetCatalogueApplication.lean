import Suite.FKSRetainBudgetBook
import Suite.FKSRetainBudgetCatalogue
import Suite.FKSGroupActiveWeights

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

def BlockerAssignment.starCatalogue
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) (v₀ : V)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight ed h s)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x)
    (hmin : ∀ e, 2 ≤ (ed e).card) (hinj : Function.Injective ed) :
    RetainedStarCatalogue ed (a.partLabel c) where
  stars := (a.starLabels c x).image Sum.inl
  defaultPoint := v₀
  star := by
    intro b
    rcases b with ⟨b,hb⟩
    apply Classical.choice
    obtain ⟨f,hf,H⟩ := Finset.mem_image.mp hb
    subst b
    exact a.positive_parts_are_stars c x hh hs he hx hmin hinj f hf

/-- Every active actual retained leaf has exactly one coverer in the
second maximizing matching. For this expectation lemma we can swap
the full matchings, while the component argument uses the stronger
actual component membership theorem. -/
theorem BlockerAssignment.catalogue_active_leaf_cover
    (a : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (a.partLabel c)) (t : Finset E)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight ed h s)
    (ht : MaximalWeight ed h t) (he : ∀ e, (ed e).Nonempty)
    (hstar : ∀ l ∈ B.stars, ∃ f ∈ s, l = Sum.inl f)
    (e : E) (heLeaf : B.isLeaf e) (hactive : B.creditData.active t (a.partLabel c e)) :
    ∃ g ∈ t, B.leaf e ∈ ed g := by
  have hform := (B.leaf_form e heLeaf).2.symm
  obtain ⟨hmem,_⟩ := heLeaf
  obtain ⟨f,hf,hfL⟩ := hstar _ hmem
  have htC : ∀ j ∈ t, B.center (a.partLabel c e) ∉ ed j := fun j hj => (hactive j hj).2
  have close (u w : Finset E) : u.biUnion (blockers ed w) ⊆ w := by
    intro g hg
    obtain ⟨j,_,hgj⟩ := Finset.mem_biUnion.mp hg
    exact (Finset.mem_filter.mp hgj).1
  obtain ⟨g,hg,_⟩ := a.label_active_leaf_cover c t s t e f
    (B.center (a.partLabel c e)) (B.leaf e) he hh hs ht
    (le_refl s) (le_refl t) (close s t) (close t s) hf hfL hform htC
  exact ⟨g,hg.1.1,hg.1.2⟩

theorem BlockerAssignment.catalogue_cover_function
    (a : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (a.partLabel c)) (t : Finset E)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight ed h s)
    (ht : MaximalWeight ed h t) (he : ∀ e, (ed e).Nonempty)
    (hstar : ∀ l ∈ B.stars, ∃ f ∈ s, l = Sum.inl f) :
    ∃ cover : E → E, ∀ e, B.isLeaf e → B.creditData.active t (a.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e) := by
  classical
  let F e := if H : B.isLeaf e ∧ B.creditData.active t (a.partLabel c e) then
    (a.catalogue_active_leaf_cover c B t hh hs ht he hstar e H.1 H.2).choose else e
  refine ⟨F,fun e h₁ h₂ => ?_⟩
  have ht' : B.isLeaf e ∧ B.creditData.active t (a.partLabel c e) := ⟨h₁,h₂⟩
  rw [show F e = (a.catalogue_active_leaf_cover c B t hh hs ht he hstar e h₁ h₂).choose by
    unfold F
    rw [dif_pos ht']]
  exact (a.catalogue_active_leaf_cover c B t hh hs ht he hstar e h₁ h₂).choose_spec

#print axioms BlockerAssignment.catalogue_active_leaf_cover
#print axioms BlockerAssignment.catalogue_cover_function
end
end FKS
