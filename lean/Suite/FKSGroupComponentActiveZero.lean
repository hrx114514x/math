import Suite.FKSGroupComponentFace

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

/-- In a star component with a single old pivot, if every opposite
neighbor is rejected then not even one retained two-edge can have
its center absent from the incoming matching. This is the activation
zero used when the four-vertex star has three rejected leaves. -/
theorem ComponentFace.rejected_star_no_active_client
    (F : ComponentFace edges h s t a b) (L : BlockerAssignment edges h s) (c : E → Option V)
    {f e : E} (center leaf : V) (ha : a = {f})
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hR : ∀ g ∈ b, h (L.pivot g) < 2*loss edges s h g)
    (hlabel : L.partLabel c e = Sum.inl f)
    (he : edges e = {center,leaf}) (hmiss : ∀ g ∈ t, center ∉ edges g) :
    False := by
  have hf : f ∈ a := by simp [ha]
  obtain ⟨g,hg,_⟩ := L.label_active_leaf_cover c t a b e f center leaf hedge hh hs ht
    F.left_subset F.right_subset (F.left_union ▸ Finset.Subset.rfl) (F.right_union ▸ Finset.Subset.rfl) hf hlabel he hmiss
  have hG := hR g hg.1.1
  obtain ⟨hP,hD⟩ := F.star_pivot_exact L ha hg.1.1
  rw [hP,hD] at hG
  linarith only [hG,hg.2.2.1,hg.2.2.2.1]

#print axioms ComponentFace.rejected_star_no_active_client
end
end FKS
