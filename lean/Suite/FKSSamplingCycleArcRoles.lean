import Suite.FKSSamplingCycleMarkPrice
import Suite.FKSSamplingActualCycleDetour

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def AppearsInSampledComponent (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (e : E) : Prop :=
  ∃ j : ↥a ⊕ ↥b,linkComponentMk ed a b j=C ∧ samplingTagLabel j=e

theorem appears_in_sample_component_sides (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (e : E) :
    AppearsInSampledComponent ed a b C e ↔
      e∈leftMatchingComponent ed a b C∨e∈rightMatchingComponent ed a b C := by
  constructor
  · rintro ⟨j,hj,hV⟩
    cases j with
    | inl j =>
      change j.val=e at hV
      subst e
      exact Or.inl ((mem_leftMatchingComponent ed a b C j.val).mpr ⟨j.property,hj⟩)
    | inr j =>
      change j.val=e at hV
      subst e
      exact Or.inr ((mem_rightMatchingComponent ed a b C j.val).mpr ⟨j.property,hj⟩)
  · rintro (H|H)
    · obtain ⟨hJ,hC⟩ := (mem_leftMatchingComponent ed a b C e).mp H
      exact ⟨Sum.inl ⟨e,hJ⟩,hC,rfl⟩
    · obtain ⟨hJ,hC⟩ := (mem_rightMatchingComponent ed a b C e).mp H
      exact ⟨Sum.inr ⟨e,hJ⟩,hC,rfl⟩

/-- Once the five actual old cycle labels survive the reroute, their
partition between the two sides is forced by matching conflicts. -/
theorem sampling_cycle_forces_actual_arc_roles (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (v : Fin 7→V) (e : Fin 5→E) (hE : Function.Injective e)
    (H : ∀ i : Fin 5,ed (e i)={v (⟨i.val+1,by omega⟩),v (⟨i.val+2,by omega⟩)})
    (hAppear : ∀ i,AppearsInSampledComponent ed a b C (e i))
    (hOld : e 0∈a ∧ e 2∈a ∧ e 4∈a)
    (hMiss : ∀ f∈b,v 1∉ed f)
    (ha : Matching ed a) (hb : Matching ed b)
    (hL : (leftMatchingComponent ed a b C).card=3) :
    leftMatchingComponent ed a b C={e 0,e 2,e 4} ∧ e 1∈b ∧ e 3∈b := by
  classical
  have H₂ : ed (e 0)={v 1,v 2} := H 0
  have H₃ : ed (e 1)={v 2,v 3} := H 1
  have H₄ : ed (e 2)={v 3,v 4} := H 2
  have H₅ : ed (e 3)={v 4,v 5} := H 3
  have H₆ : ed (e 4)={v 5,v 6} := H 4
  obtain ⟨hLA,hRB,_,_⟩ := matchingComponent_closures ed a b C
  have hRight (i : Fin 5) (hh : e i∉a) : e i∈rightMatchingComponent ed a b C :=
    ((appears_in_sample_component_sides ed a b C (e i)).mp (hAppear i)).resolve_left (fun H=>hh (hLA H))
  have hLeft (i : Fin 5) (hh : e i∉b) : e i∈leftMatchingComponent ed a b C :=
    ((appears_in_sample_component_sides ed a b C (e i)).mp (hAppear i)).resolve_right (fun H=>hh (hRB H))
  have h3b : e 1∈b := hRB (hRight 1 (by
    intro h3a
    have HD := ha (e 0) hOld.1 (e 1) h3a (fun F=>by have G:=hE F; omega)
    exact (Finset.disjoint_left.mp HD) (show v 2∈ed (e 0) by simp [H₂])
      (show v 2∈ed (e 1) by simp [H₃])))
  have h5b : e 3∈b := hRB (hRight 3 (by
    intro h5a
    have HD := ha (e 2) hOld.2.1 (e 3) h5a (fun F=>by have G:=hE F; omega)
    exact (Finset.disjoint_left.mp HD) (show v 4∈ed (e 2) by simp [H₄])
      (show v 4∈ed (e 3) by simp [H₅])))
  have h2L : e 0∈leftMatchingComponent ed a b C := hLeft 0 (by
    intro h2b
    exact hMiss (e 0) h2b (by simp [H₂]))
  have h4L : e 2∈leftMatchingComponent ed a b C := hLeft 2 (by
    intro h4b
    have HD := hb (e 1) h3b (e 2) h4b (fun F=>by have G:=hE F; omega)
    exact (Finset.disjoint_left.mp HD) (show v 3∈ed (e 1) by simp [H₃])
      (show v 3∈ed (e 2) by simp [H₄]))
  have h6L : e 4∈leftMatchingComponent ed a b C := hLeft 4 (by
    intro h6b
    have HD := hb (e 3) h5b (e 4) h6b (fun F=>by have G:=hE F; omega)
    exact (Finset.disjoint_left.mp HD) (show v 5∈ed (e 3) by simp [H₅])
      (show v 5∈ed (e 4) by simp [H₆]))
  refine ⟨(Finset.eq_of_subset_of_card_le ?_ ?_).symm,h3b,h5b⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    all_goals assumption
  · have H02 : e 0≠e 2 := fun F=>by have G:=hE F; omega
    have H04 : e 0≠e 4 := fun F=>by have G:=hE F; omega
    have H24 : e 2≠e 4 := fun F=>by have G:=hE F; omega
    rw [hL,Finset.card_insert_of_not_mem (by simp [H02,H04]),Finset.card_pair H24]

#print axioms sampling_cycle_forces_actual_arc_roles
end
end FKS
