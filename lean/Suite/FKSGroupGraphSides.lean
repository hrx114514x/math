import Suite.FKSGroupGraphTwo

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Count the tagged vertices by sides, without identifying equal
original edge labels present in both matching copies. -/
theorem actualComponentVertices_card (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    (actualComponentVertices edges s t C).card =
      (leftMatchingComponent edges s t C).card + (rightMatchingComponent edges s t C).card := by
  classical
  let L := s.attach.filter (fun e => linkComponentMk edges s t (Sum.inl e) = C)
  let R := t.attach.filter (fun e => linkComponentMk edges s t (Sum.inr e) = C)
  let a : (↥s) → ((↥s) ⊕ (↥t)) := Sum.inl
  let b : (↥t) → ((↥s) ⊕ (↥t)) := Sum.inr
  have H : actualComponentVertices edges s t C = L.image a ∪ R.image b := by
    ext v
    cases v with
    | inl e => simp [actualComponentVertices,L,R,a,b]
    | inr e => simp [actualComponentVertices,L,R,a,b]
  have hdisj : Disjoint (L.image a) (R.image b) := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨f,hf,H⟩ := Finset.mem_image.mp hu
    cases H
  rw [H,Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  unfold leftMatchingComponent rightMatchingComponent
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]

/-- The ordinary-cost bound for a literal two-vertex side supplied only
with the tree cardinality equality, not a chosen common neighbor. -/
theorem actual_tree_two_side_ordinary
    (edges : E → Finset V) (s t : Finset E) (h : E → ℝ)
    (C : MatchingLinkComponent edges s t) (assign : BlockerAssignment edges h t)
    (e f : E) (hne : e ≠ f)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hleft : leftMatchingComponent edges s t C = {e,f})
    (htree : (actualComponentVertices edges s t C).card = (actualComponentLinks edges s t C).card+1)
    (he : 2 ≤ (edges e).card) (hf : 2 ≤ (edges f).card) :
    ordinaryChoiceMean assign e + ordinaryChoiceMean assign f ≤ 13/14 := by
  have H := htree
  rw [actualComponentVertices_card,hleft] at H
  have H' : ({e,f} : Finset E).card = 2 := by simp [hne]
  rw [H'] at H
  obtain ⟨g,hg⟩ := two_vertex_tree_common_neighbor edges s t h C e f hne hedge hh hs ht hleft (by omega)
  exact two_vertex_matchingComponent_ordinary edges s t h C assign e f g hne hedge hh hs ht hleft hg he hf

#print axioms actualComponentVertices_card
#print axioms actual_tree_two_side_ordinary
end
end FKS
