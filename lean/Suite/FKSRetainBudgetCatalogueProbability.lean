import Suite.FKSRetainBudgetCatalogue
import Suite.FKSRetainBudgetCenter

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C]
variable {ed : E → Finset V} {label : E → C}

def RetainedStarCatalogue.avoidingEdges (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) : Finset E :=
  (B.star ⟨c,hc⟩).avoid.image Subtype.val

theorem RetainedStarCatalogue.avoiding_label (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (g : E) (hg : g ∈ B.avoidingEdges c hc) :
    label g = c := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hg
  exact u.2

/-- For one actual retained part, missing the center and all avoiding
edges is exactly missing the center and the entire part. -/
theorem RetainedStarCatalogue.active_iff_miss (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (t : Finset E) :
    B.creditData.active t c ↔
      Disjoint t ((Finset.univ.filter (fun e => B.center c ∈ ed e)) ∪ B.avoidingEdges c hc) := by
  classical
  constructor
  · intro H
    apply Finset.disjoint_left.mpr
    intro g hg hbad
    rcases Finset.mem_union.mp hbad with Hpt | Hav
    · exact (H g hg).2 (Finset.mem_filter.mp Hpt).2
    · exact (H g hg).1 (B.avoiding_label c hc g Hav)
  · intro H g hg
    have hmiss : B.center c ∉ ed g := by
      intro Hpt
      exact Finset.disjoint_left.mp H hg
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Hpt⟩))
    refine ⟨?_,hmiss⟩
    intro hl
    let A := B.star ⟨c,hc⟩
    let u : {e : E // label e = c} := ⟨g,hl⟩
    obtain htwo | hav := Finset.mem_union.mp
      (show u ∈ A.two ∪ A.large ∪ A.avoid from A.partition.symm ▸ Finset.mem_univ u)
    · rcases Finset.mem_union.mp htwo with Htwo | Hlarge
      · apply hmiss
        unfold RetainedStarCatalogue.center
        rw [dif_pos hc]
        change A.center ∈ ed u.1
        rw [← (A.two_form u Htwo).2]
        simp
      · apply hmiss
        unfold RetainedStarCatalogue.center
        rw [dif_pos hc]
        exact (A.high_center u Hlarge).2
    · exact Finset.disjoint_left.mp H hg (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u,hav,rfl⟩))

theorem RetainedStarCatalogue.avoiding_mass_equal (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (y : E → ℝ) :
    (∑ e ∈ B.avoidingEdges c hc, y e) = ∑ e ∈ (B.star ⟨c,hc⟩).avoid, y e.1 := by
  classical
  unfold RetainedStarCatalogue.avoidingEdges
  rw [Finset.sum_image]
  exact fun _ _ _ _ hh => Subtype.ext hh

theorem RetainedStarCatalogue.active_probability (B : RetainedStarCatalogue ed label)
    (c : C) (hc : c ∈ B.stars) (x : E → ℝ) (p : Finset E → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hpm : (∑ t, p t) = 1)
    (hx : Feasible ed x) (hz : ∀ e, marginal p e ≤ edgeMass ed x e)
    (hmin : ∀ e, 2 ≤ (ed e).card) :
    let w := ∑ e ∈ B.avoidingEdges c hc, edgeMass ed x e
    1/3-w ≤ (open Classical in ∑ t, if B.creditData.active t c then p t else 0) := by
  classical
  dsimp only
  have H := star_activation_probability ed p (edgeMass ed x) (B.center c)
    (B.avoidingEdges c hc) hp hpm hz (center_point_mass_bound ed x (B.center c) hx hmin)
  dsimp only at H
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : B.creditData.active t c
  · rw [if_pos h, if_pos ((B.active_iff_miss c hc t).mp h)]
  · have hd : ¬ Disjoint t ((Finset.univ.filter (fun e => B.center c ∈ ed e)) ∪ B.avoidingEdges c hc) :=
      fun hd => h ((B.active_iff_miss c hc t).mpr hd)
    rw [if_neg h, if_neg hd]

#print axioms RetainedStarCatalogue.active_iff_miss
#print axioms RetainedStarCatalogue.active_probability
end
end FKS
