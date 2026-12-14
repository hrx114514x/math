import Suite.FKSGroupCapacityPriceCone
import Suite.FKSEqualityPrescribedFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def CapacityLawHull (ed : E→Finset V) (b : V→ℕ) : Set (E→ℝ) :=
  {p | ∃ q : Finset E→ℝ,CapacityLaw ed b q ∧ ∀ e,marginal q e=p e}

def capacityPrescribedFace (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ) : Set (E→ℝ) :=
  {p∈CapacityLawHull ed b | ∀ S,IsCapacitySaturatedGroup ed b x (fun _ => 0) S →
    (∑ e∈S,p e)=∑ e∈S,edgeMass ed x e}

def capacityAllSupportingEqualities (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ) : Set (E→ℝ) :=
  {p∈CapacityLawHull ed b |
    ∀ w,SupportsCapacityPrice ed b w (edgeMass ed x)→ objective w p=objective w (edgeMass ed x)}

theorem capacity_groupCoordinatePrice_supports (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (S : Finset E) (H : IsCapacitySaturatedGroup ed b x (fun _ => 0) S) :
    SupportsCapacityPrice ed b (groupCoordinatePrice S) (edgeMass ed x) := by
  rcases H with ⟨v,hE,hS,_,_⟩|⟨hP,hU⟩
  · exact capacity_face_singletons_supports ed b x v S hE hS
  · exact capacity_face_plane_supports ed b x (fun _ => 0) S hP hU

/-- Exactly the manuscript's singleton and saturated plane equations
cut out the intersection of all supporting equalities on the residual
positive capacity polytope. -/
theorem capacity_prescribed_eq_all_supports (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x)
    (hPos : ∀ e,0<x e) (hstrict : ∀ e,(ed e).card=1→x e<1) :
    capacityPrescribedFace ed b x=capacityAllSupportingEqualities ed b x := by
  ext p
  constructor
  · intro h
    change p∈CapacityLawHull ed b ∧ _ at h
    refine ⟨h.1,fun w hS => ?_⟩
    have hw : CapacityHasSaturatedPrices ed b x w := ⟨
      fun e => capacity_support_price_nonnegative ed b x w hne hx hS e (hPos e),
      capacity_supporting_price_positive_groups ed b x w hne hx hPos hstrict hS⟩
    have hEq (S : Finset E) (HS : IsCapacitySaturatedGroup ed b x w S) :
        (∑ e∈S,p e)=∑ e∈S,edgeMass ed x e :=
      h.2 S (capacity_group_reprice ed b x w (fun _ => 0) S HS (fun _ _ _ _ => rfl))
    exact le_antisymm (capacity_saturated_price_compare ed b x w hne hw _ _ (fun S HS => (hEq S HS).le))
      (capacity_saturated_price_compare ed b x w hne hw _ _ (fun S HS => (hEq S HS).ge))
  · intro h
    change p∈CapacityLawHull ed b ∧ _ at h
    refine ⟨h.1,fun S HS => ?_⟩
    have H := h.2 (groupCoordinatePrice S) (capacity_groupCoordinatePrice_supports ed b x S HS)
    change objective (unitGroupPrice S) p=objective (unitGroupPrice S) (edgeMass ed x) at H
    simpa only [objective_unitGroupPrice] using H

#print axioms capacity_prescribed_eq_all_supports
end
end FKS
