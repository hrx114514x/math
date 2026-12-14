import Suite.FKSGroupGainCleanLeafCover

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

def RetainedStarCatalogue.gainAdaptiveDoubleCandidate
    (B : RetainedStarCatalogue ed label) (keep : E→Prop)
    (t : Finset E) (c : C) (g : E) : Prop :=
  ((Finset.univ : Finset E).filter (fun e => B.isLeaf e ∧ label e=c ∧ keep e)).card=4 ∧
    g∈t ∧ (ed g).card=2 ∧
      ∃ e₁ e₂, B.isLeaf e₁ ∧ B.isLeaf e₂ ∧ label e₁=c ∧ label e₂=c ∧
        keep e₁ ∧ keep e₂ ∧ B.leaf e₁∈ed g ∧ B.leaf e₂∈ed g ∧ B.leaf e₁≠B.leaf e₂

def RetainedStarCatalogue.gainAdaptiveDouble
    (B : RetainedStarCatalogue ed label) (keep : E→Prop)
    (t : Finset E) (c : C) : Option E :=
  if H : ∃ g,B.gainAdaptiveDoubleCandidate keep t c g then some H.choose else none

theorem RetainedStarCatalogue.gainAdaptiveDouble_spec
    (B : RetainedStarCatalogue ed label) (keep : E→Prop)
    (t : Finset E) (c : C) (g : E)
    (hg : B.gainAdaptiveDouble keep t c=some g) :
    B.gainAdaptiveDoubleCandidate keep t c g := by
  unfold RetainedStarCatalogue.gainAdaptiveDouble at hg
  split at hg
  · rename_i H
    obtain rfl := Option.some.inj hg
    exact H.choose_spec
  · contradiction

/-- Use the actual adaptive four-leaf selector in the same uniquely
oriented intersection-credit ledger, including its exact original
two-point incidence proof. -/
def RetainedStarCatalogue.gainAdaptiveCreditData
    (B : RetainedStarCatalogue ed label) (keep : Finset E→E→Prop) :
    RetainedCreditData ed label where
  center := B.center
  isLeaf := B.isLeaf
  leaf := B.leaf
  avoids := B.avoids
  leaf_edge := B.leaf_form
  avoids_center := B.avoid_form
  doubleCover := fun t c => B.gainAdaptiveDouble (keep t) t c
  doubleCover_spec := by
    intro t c g h
    have HH := B.gainAdaptiveDouble_spec (keep t) t c g h
    obtain ⟨_,hg,h2,e₁,e₂,h₁,h₂,hc₁,hc₂,_,_,hV₁,hV₂,hn⟩ := HH
    exact ⟨hg,h2,e₁,e₂,h₁,h₂,hc₁,hc₂,hV₁,hV₂,hn⟩

theorem RetainedStarCatalogue.gainAdaptiveDouble_iff
    (B : RetainedStarCatalogue ed label) (keep : E→Prop)
    (t : Finset E) (c : C) :
    (B.gainAdaptiveDouble keep t c).isSome=true ↔
      ∃ g,B.gainAdaptiveDoubleCandidate keep t c g := by
  unfold RetainedStarCatalogue.gainAdaptiveDouble
  split <;> simp_all

#print axioms RetainedStarCatalogue.gainAdaptiveCreditData
#print axioms RetainedStarCatalogue.gainAdaptiveDouble_iff
end
end FKS
