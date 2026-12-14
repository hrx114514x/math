import Suite.FKSGroupComponentResidualBasic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

/-- The actual leaf count over any set of chosen-cover labels agrees
with the physical-client count over the selected part of the component
covering side. This is an equality, not only a capacity bound. -/
theorem RetainedStarCatalogue.filtered_clients_eq
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (f : E) (hf : f ∈ a) (hF : Sum.inl f ∈ B.stars) (hA : B.creditData.active t (Sum.inl f))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e))
    (keep : E → Prop) [DecidablePred keep] :
    (((B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => keep (cover e.1))).image Subtype.val) =
      coveredGroupClients L c f (B.center (.inl f)) (b.filter keep) := by
  classical
  ext e
  rw [L.covered_catalogue_clients_eq c B f hF (b.filter keep)]
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hu₂,hRank⟩ := Finset.mem_filter.mp hu
    have hLe : u.1 ∈ B.leafEdges (.inl f) hF := Finset.mem_image.mpr ⟨u,hu₂,rfl⟩
    obtain ⟨hL,hLab⟩ := (B.mem_leafEdges _ _ _).mp hLe
    have hc' := hc u.1 hL (hLab.symm ▸ hA)
    have hB := B.chosen_cover_in_component F L c cover hedge hh hs ht f u.1 hf hLab hL hA hc'
    exact Finset.mem_filter.mpr ⟨hLe,Finset.mem_biUnion.mpr
      ⟨cover u.1,Finset.mem_filter.mpr ⟨hB,hRank⟩,hc'.2⟩⟩
  · intro hi
    obtain ⟨hLe,hpoint⟩ := Finset.mem_filter.mp hi
    obtain ⟨hL,hLab⟩ := (B.mem_leafEdges _ _ _).mp hLe
    have hc' := hc e hL (hLab.symm ▸ hA)
    obtain ⟨g,hg,hgpt⟩ := Finset.mem_biUnion.mp hpoint
    obtain ⟨hgb,hRank⟩ := Finset.mem_filter.mp hg
    have heq : cover e = g := by
      by_contra H
      exact Finset.disjoint_left.mp (ht.1 (cover e) hc'.1 g (F.right_subset hgb) H) hc'.2 hgpt
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hLe
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,heq.symm ▸ hRank⟩,rfl⟩

theorem RetainedStarCatalogue.filtered_count_eq
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (f : E) (hf : f ∈ a) (hF : Sum.inl f ∈ B.stars) (hA : B.creditData.active t (Sum.inl f))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e))
    (keep : E → Prop) [DecidablePred keep] :
    ((B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => keep (cover e.1))).card =
      (coveredGroupClients L c f (B.center (.inl f)) (b.filter keep)).card := by
  rw [← B.filtered_clients_eq F L c cover hedge hh hs ht f hf hF hA hc keep,
    Finset.card_image_of_injective _ Subtype.val_injective]

theorem RetainedStarCatalogue.active_two_rank_cover_bound
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (f : E) (hf : f ∈ a) (hF : Sum.inl f ∈ B.stars) (hA : B.creditData.active t (Sum.inl f))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    let p := (b.filter (fun g => (ed g).card = 2)).card
    ((B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => (ed (cover e.1)).card=2)).card ≤ min (2*p) (p+1) := by
  dsimp only
  rw [B.filtered_count_eq F L c cover hedge hh hs ht f hf hF hA hc (fun g => (ed g).card=2)]
  exact actual_two_cover_leaf_count L c f (B.center (.inl f)) _ hli
    (fun g hg => (Finset.mem_filter.mp hg).2)
    (fun g hg => (hA g (F.right_subset (Finset.mem_filter.mp hg).1)).2)

#print axioms RetainedStarCatalogue.filtered_count_eq
#print axioms RetainedStarCatalogue.active_two_rank_cover_bound
end
end FKS
