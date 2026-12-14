import Suite.FKSRetainBudgetClassification
import Suite.FKSRetainBudgetCreditIdentity

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C]

/-- All positive-deficit stars from one fixed retained partition. No second
matching appears in the catalogue or in the distinguished leaf data. -/
structure RetainedStarCatalogue (ed : E → Finset V) (label : E → C) where
  stars : Finset C
  defaultPoint : V
  star : ∀ c : {c : C // c ∈ stars},
    ActualStarPartition (fun e : {e : E // label e = c.1} => ed e.1)

variable {ed : E → Finset V} {label : E → C}

def RetainedStarCatalogue.center (B : RetainedStarCatalogue ed label) (c : C) : V :=
  if hc : c ∈ B.stars then (B.star ⟨c,hc⟩).center else B.defaultPoint

def RetainedStarCatalogue.leaf (B : RetainedStarCatalogue ed label) (e : E) : V :=
  if hc : label e ∈ B.stars then (B.star ⟨label e,hc⟩).leaf ⟨e,rfl⟩ else B.defaultPoint

def RetainedStarCatalogue.isLeaf (B : RetainedStarCatalogue ed label) (e : E) : Prop :=
  ∃ hc : label e ∈ B.stars, (⟨e,rfl⟩ : {f : E // label f = label e}) ∈
    (B.star ⟨label e,hc⟩).two

def RetainedStarCatalogue.avoids (B : RetainedStarCatalogue ed label) (e : E) : Prop :=
  ∃ hc : label e ∈ B.stars, (⟨e,rfl⟩ : {f : E // label f = label e}) ∈
    (B.star ⟨label e,hc⟩).avoid

def RetainedStarCatalogue.four (B : RetainedStarCatalogue ed label) (c : C) : Prop :=
  ∃ hc : c ∈ B.stars, (B.star ⟨c,hc⟩).two.card = 4

theorem RetainedStarCatalogue.leaf_form (B : RetainedStarCatalogue ed label) (e : E)
    (he : B.isLeaf e) :
    (ed e).card = 2 ∧ ({B.center (label e),B.leaf e} : Finset V) = ed e := by
  obtain ⟨h,h'⟩ := he
  rw [RetainedStarCatalogue.center,dif_pos h,RetainedStarCatalogue.leaf,dif_pos h]
  exact (B.star ⟨label e,h⟩).two_form ⟨e,rfl⟩ h'

theorem RetainedStarCatalogue.avoid_form (B : RetainedStarCatalogue ed label) (e : E)
    (he : B.avoids e) :
    3 ≤ (ed e).card ∧ B.center (label e) ∉ ed e := by
  obtain ⟨h,h'⟩ := he
  rw [RetainedStarCatalogue.center,dif_pos h]
  exact (B.star ⟨label e,h⟩).high_avoid ⟨e,rfl⟩ h'

def RetainedStarCatalogue.doubleCandidate (B : RetainedStarCatalogue ed label)
    (t : Finset E) (c : C) (g : E) : Prop :=
  B.four c ∧ g ∈ t ∧ (ed g).card = 2 ∧
    ∃ e₁ e₂, B.isLeaf e₁ ∧ B.isLeaf e₂ ∧ label e₁ = c ∧ label e₂ = c ∧
      B.leaf e₁ ∈ ed g ∧ B.leaf e₂ ∈ ed g ∧ B.leaf e₁ ≠ B.leaf e₂

/-- An actual double cover is chosen only if the star has precisely
four leaves and two distinct eligible leaf vertices lie on a two-edge. -/
def RetainedStarCatalogue.double (B : RetainedStarCatalogue ed label)
    (t : Finset E) (c : C) : Option E := open Classical in
  if H : ∃ g, B.doubleCandidate t c g then some H.choose else none

theorem RetainedStarCatalogue.double_spec (B : RetainedStarCatalogue ed label)
    (t : Finset E) (c : C) (g : E) (h : B.double t c = some g) :
    B.doubleCandidate t c g := by
  classical
  unfold RetainedStarCatalogue.double at h
  split at h
  · rename_i H
    obtain rfl := Option.some.inj h
    exact H.choose_spec
  · contradiction

theorem RetainedStarCatalogue.double_iff (B : RetainedStarCatalogue ed label)
    (t : Finset E) (c : C) :
    (B.double t c).isSome = true ↔ ∃ g, B.doubleCandidate t c g := by
  classical
  unfold RetainedStarCatalogue.double
  split <;> simp_all

def RetainedStarCatalogue.creditData (B : RetainedStarCatalogue ed label) :
    RetainedCreditData ed label where
  center := B.center
  isLeaf := B.isLeaf
  leaf := B.leaf
  avoids := B.avoids
  leaf_edge := B.leaf_form
  avoids_center := B.avoid_form
  doubleCover := B.double
  doubleCover_spec := fun t c g hg => (B.double_spec t c g hg).2

#print axioms RetainedStarCatalogue.leaf_form
#print axioms RetainedStarCatalogue.double_iff
#print axioms RetainedStarCatalogue.creditData
end
end FKS
