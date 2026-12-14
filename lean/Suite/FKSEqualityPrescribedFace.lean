import Suite.FKSEqualityPriceCone

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def unitGroupPrice (S : Finset E) (e : E) : ℝ := if e∈S then 1 else 0

theorem objective_unitGroupPrice (S : Finset E) (p : E → ℝ) :
    objective (unitGroupPrice S) p=∑ e∈S,p e := by
  classical
  have H : Finset.univ.filter (fun e => e∈S)=S := by ext; simp
  calc
    _ = ∑ e, if e∈S then p e else 0 := by simp only [objective,unitGroupPrice,ite_mul,one_mul,zero_mul]
    _ = _ := by rw [← Finset.sum_filter,H]

theorem unitGroupPrice_supporting (ed : E → Finset V) (x : E → ℝ) (S : Finset E)
    (hs : IsSaturatedGroup ed x (fun _ => 0) S) :
    SupportsDiscount ed x (unitGroupPrice S) := by
  intro m hm
  rw [← objective_indicator,objective_unitGroupPrice,objective_unitGroupPrice,
    saturated_group_mass ed x (fun _ => 0) S hs,saturated_group_indicator_sum]
  exact_mod_cast (saturated_group_finite_matching_cap ed x (fun _ => 0) S hs m hm)

def prescribedFace (ed : E → Finset V) (x : E → ℝ) : Set (E → ℝ) :=
  {p ∈ LawHull ed | ∀ S, IsSaturatedGroup ed x (fun _ => 0) S → (∑ e∈S,p e)=1}

def allSupportingEqualities (ed : E → Finset V) (x : E → ℝ) : Set (E → ℝ) :=
  {p ∈ LawHull ed | ∀ w, SupportsDiscount ed x w → objective w p=objective w (edgeMass ed x)}

/-- At positive x, the intersection of every supporting equality is
    exactly the listed saturated-component equations. -/
theorem prescribedFace_eq_allSupportingEqualities (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hp : ∀ e, 0 < x e) :
    prescribedFace ed x=allSupportingEqualities ed x := by
  ext p
  constructor
  · intro h
    change p∈LawHull ed ∧ _ at h
    refine ⟨h.1,fun w hw => ?_⟩
    have hW := (supportsDiscount_iff_saturated_prices ed x w he hx hp).mp hw
    have hEq (S : Finset E) (hS : IsSaturatedGroup ed x w S) :
        (∑ e∈S,p e)=(∑ e∈S,edgeMass ed x e) :=
      (h.2 S (saturated_group_reprice ed x w S hS)).trans (saturated_group_mass ed x w S hS).symm
    exact le_antisymm (saturated_price_compare ed x w he hW _ _ (fun S hS => (hEq S hS).le))
      (saturated_price_compare ed x w he hW _ _ (fun S hS => (hEq S hS).ge))
  · intro h
    change p∈LawHull ed ∧ _ at h
    refine ⟨h.1,fun S hS => ?_⟩
    have H := h.2 (unitGroupPrice S) (unitGroupPrice_supporting ed x S hS)
    simp_rw [objective_unitGroupPrice] at H
    exact H.trans (saturated_group_mass ed x (fun _ => 0) S hS)

#print axioms prescribedFace_eq_allSupportingEqualities
end
end FKS
