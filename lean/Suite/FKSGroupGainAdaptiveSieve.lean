import Suite.FKSGroupGainAdaptiveDouble
import Suite.FKSRetainBudgetCatalogueSum
import Suite.FKSGroupGainStarRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

def RetainedStarCatalogue.gainFilteredCreditData
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) : RetainedCreditData ed label where
  center := B.center
  isLeaf := fun e => B.isLeaf e ∧ keep e
  leaf := B.leaf
  avoids := B.avoids
  leaf_edge := fun e h => B.leaf_form e h.1
  avoids_center := B.avoid_form
  doubleCover := fun t c => B.gainAdaptiveDouble keep t c
  doubleCover_spec := by
    intro t c g h
    have HH := B.gainAdaptiveDouble_spec keep t c g h
    obtain ⟨_,hg,h2,e₁,e₂,h₁,h₂,hc₁,hc₂,hk₁,hk₂,hV₁,hV₂,hn⟩ := HH
    exact ⟨hg,h2,e₁,e₂,⟨h₁,hk₁⟩,⟨h₂,hk₂⟩,hc₁,hc₂,hV₁,hV₂,hn⟩

def RetainedStarCatalogue.gainStarDrop (B : RetainedStarCatalogue ed label)
    (j : {c : C // c∈B.stars}) (keep : E→Prop) : Finset {e : E // label e=j.1} :=
  (B.star j).two.filter (fun e => ¬keep e.1)

theorem RetainedStarCatalogue.gainStarDrop_subset
    (B : RetainedStarCatalogue ed label) (j : {c : C // c∈B.stars}) (keep : E→Prop) :
    B.gainStarDrop j keep⊆(B.star j).two :=
  Finset.filter_subset _ _

theorem RetainedStarCatalogue.gainStarLive_mem
    (B : RetainedStarCatalogue ed label) (j : {c : C // c∈B.stars}) (keep : E→Prop)
    (e : {e : E // label e=j.1}) :
    e∈(B.star j).two ∧ e∉B.gainStarDrop j keep ↔ e∈(B.star j).two ∧ keep e.1 := by
  unfold RetainedStarCatalogue.gainStarDrop
  simp only [Finset.mem_filter]
  tauto

theorem RetainedStarCatalogue.gainStarLive_image
    (B : RetainedStarCatalogue ed label) (j : {c : C // c∈B.stars}) (keep : E→Prop) :
    (((B.star j).two.subtype (fun e => e∉B.gainStarDrop j keep)).image
      (fun e => e.1.1))=
      Finset.univ.filter (fun e => B.isLeaf e ∧ label e=j.1 ∧ keep e) := by
  classical
  rcases j with ⟨c,hc⟩
  ext e
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨e',hn⟩,hs,rfl⟩
    obtain ⟨e,hℓ⟩ := e'
    cases hℓ
    exact ⟨⟨hc,Finset.mem_subtype.mp hs⟩,rfl,
      (B.gainStarLive_mem ⟨_,hc⟩ keep ⟨e,rfl⟩).mp ⟨Finset.mem_subtype.mp hs,hn⟩ |>.2⟩
  · rintro ⟨hleaf,hc',hk⟩
    subst c
    have HH : (⟨e,rfl⟩ : {f : E // label f=label e})∈(B.star ⟨label e,hc⟩).two := by
      obtain ⟨hc',H⟩ := hleaf
      exact H
    have hn := ((B.gainStarLive_mem ⟨_,hc⟩ keep ⟨e,rfl⟩).mpr ⟨HH,hk⟩).2
    exact ⟨⟨⟨e,rfl⟩,hn⟩,Finset.mem_subtype.mpr HH,rfl⟩

theorem RetainedStarCatalogue.gainStarLive_card
    (B : RetainedStarCatalogue ed label) (j : {c : C // c∈B.stars}) (keep : E→Prop) :
    ((B.star j).two.subtype (fun e => e∉B.gainStarDrop j keep)).card =
      ((Finset.univ : Finset E).filter (fun e => B.isLeaf e ∧ label e=j.1 ∧ keep e)).card := by
  rw [← B.gainStarLive_image j keep]
  exact (Finset.card_image_of_injOn fun _ _ _ _ h => Subtype.ext (Subtype.ext h)).symm

theorem RetainedStarCatalogue.gain_adaptive_double_has_four
    (B : RetainedStarCatalogue ed label) (j : {c : C // c∈B.stars})
    (keep : E→Prop) (t : Finset E) (h : (B.gainAdaptiveDouble keep t j.1).isSome=true) :
    ((B.star j).two.subtype (fun e => e∉B.gainStarDrop j keep)).card=4 := by
  obtain ⟨g,hg⟩ := (B.gainAdaptiveDouble_iff keep t j.1).mp h
  exact (B.gainStarLive_card j keep).trans hg.1

#print axioms RetainedStarCatalogue.gainFilteredCreditData
#print axioms RetainedStarCatalogue.gain_adaptive_double_has_four
end
end FKS
