import Suite.FKSGroupGraph
import Suite.FKSGroupSmallOrdinary

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual component sides are the exact unions of each other's blocker
sets: the reverse inclusion follows from no isolated vertices. -/
theorem matchingComponent_blocker_unions (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t)
    (hedge : ∀ e, (edges e).Nonempty) (h : E → ℝ) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t) :
    let a := leftMatchingComponent edges s t C
    let b := rightMatchingComponent edges s t C
    a.biUnion (blockers edges t) = b ∧ b.biUnion (blockers edges s) = a := by
  classical
  intro a b
  obtain ⟨ha,hb,hab,hba⟩ := matchingComponent_closures edges s t C
  constructor
  · refine Finset.Subset.antisymm hab ?_
    intro f hf
    obtain ⟨e,he⟩ := maximalWeight_meets edges hedge h hh s hs f
    have hea := hba (Finset.mem_biUnion.mpr ⟨f,hf,he⟩)
    exact Finset.mem_biUnion.mpr ⟨e,hea,Finset.mem_filter.mpr
      ⟨hb hf,fun Hd => (Finset.mem_filter.mp he).2 Hd.symm⟩⟩
  · refine Finset.Subset.antisymm hba ?_
    intro e he
    obtain ⟨f,hf⟩ := maximalWeight_meets edges hedge h hh t ht e
    have hfb := hab (Finset.mem_biUnion.mpr ⟨e,he,hf⟩)
    exact Finset.mem_biUnion.mpr ⟨f,hfb,Finset.mem_filter.mpr
      ⟨ha he,fun Hd => (Finset.mem_filter.mp hf).2 Hd.symm⟩⟩

/-- The ordinary-cost bound for a literal two-vertex side of a connected
component, provided its common opposite neighbor is unique. -/
theorem two_vertex_matchingComponent_ordinary
    (edges : E → Finset V) (s t : Finset E) (h : E → ℝ)
    (C : MatchingLinkComponent edges s t) (assign : BlockerAssignment edges h t)
    (e f g : E) (hne : e ≠ f)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hleft : leftMatchingComponent edges s t C = {e,f})
    (hgeme : blockers edges t e ∩ blockers edges t f = {g})
    (he : 2 ≤ (edges e).card) (hf : 2 ≤ (edges f).card) :
    ordinaryChoiceMean assign e + ordinaryChoiceMean assign f ≤ 13/14 := by
  have H := (matchingComponent_blocker_unions edges s t C hedge h hh hs ht).1
  rw [hleft,Finset.biUnion_insert,Finset.singleton_biUnion] at H
  have Hw := (matchingComponent_exchange edges s t hedge h (fun j => (hh j).le) hs ht C).1.symm
  rw [hleft,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at Hw
  exact actual_two_vertex_ordinary assign _ e f g H hgeme Hw he hf

/-- An actual one-vertex component-side center is always strict. -/
theorem star_matchingComponent_center_strict
    (edges : E → Finset V) (s t : Finset E) (h : E → ℝ)
    (C : MatchingLinkComponent edges s t) (assign : BlockerAssignment edges h t)
    (e : E) (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hleft : leftMatchingComponent edges s t C = {e}) :
    ordinaryChoiceMean assign e = 0 := by
  have H := (matchingComponent_blocker_unions edges s t C hedge h hh hs ht).1
  rw [hleft,Finset.singleton_biUnion] at H
  have Hw := (matchingComponent_exchange edges s t hedge h (fun j => (hh j).le) hs ht C).1.symm
  rw [hleft,Finset.sum_singleton] at Hw
  exact star_component_center_strict assign e hh (H.symm ▸ Hw)

#print axioms matchingComponent_blocker_unions
#print axioms two_vertex_matchingComponent_ordinary
#print axioms star_matchingComponent_center_strict
end
end FKS
