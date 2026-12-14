import Suite.FKSGroupComponentResidualDef
import Suite.FKSRetainBudgetCoverageCount
import Suite.FKSRetainBudgetRankCounts

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {label : E → E ⊕ E}

theorem RetainedStarCatalogue.pivotResidual_nonneg
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t : Finset E) (f : E) :
    0 ≤ B.pivotResidual rank t f := by
  classical
  unfold RetainedStarCatalogue.pivotResidual RetainedStarCatalogue.residualAt
  split
  · split
    · exact (B.star _).localResidual_nonneg _ _
    · exact le_rfl
  · exact le_rfl

theorem RetainedStarCatalogue.pivotResidual_le_third
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t : Finset E) (f : E) :
    B.pivotResidual rank t f ≤ 1/3 := by
  classical
  unfold RetainedStarCatalogue.pivotResidual RetainedStarCatalogue.residualAt
  split
  · split
    · exact (B.star _).localResidual_le_third _ _
    · norm_num
  · norm_num

theorem RetainedStarCatalogue.sum_pivotResidual_le_third
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t a : Finset E) :
    (∑ f ∈ a,B.pivotResidual rank t f) ≤ (a.card:ℝ)/3 :=
  (Finset.sum_le_sum (fun f (_ : f ∈ a) => B.pivotResidual_le_third rank t f)).trans_eq
    (by simp [nsmul_eq_mul]; ring)

theorem RetainedStarCatalogue.leaf_at_label
    (B : RetainedStarCatalogue ed label) (l : E ⊕ E) (hl : l ∈ B.stars)
    (e : {e : E // label e=l}) : B.leaf e.1 = (B.star ⟨l,hl⟩).leaf e := by
  obtain ⟨e,he⟩ := e
  subst l
  simp [RetainedStarCatalogue.leaf,hl]

/-- The externally chosen cover function, when valid on active leaves,
must return the component coverer, not any edge outside the incoming side. -/
theorem RetainedStarCatalogue.chosen_cover_in_component
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (f e : E) (hf : f ∈ a) (hLab : L.partLabel c e = Sum.inl f)
    (hLeaf : B.isLeaf e) (hActive : B.creditData.active t (Sum.inl f))
    (hc : cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    cover e ∈ b := by
  have hForm := (B.leaf_form e hLeaf).2.symm
  rw [hLab] at hForm
  obtain ⟨g,hg,_⟩ := L.label_active_leaf_cover c t a b e f (B.center (.inl f)) (B.leaf e) hedge hh hs ht
    F.left_subset F.right_subset (F.left_union ▸ Finset.Subset.rfl) (F.right_union ▸ Finset.Subset.rfl)
    hf hLab hForm (fun j hj => (hActive j hj).2)
  have H : cover e = g := by
    by_contra H
    exact Finset.disjoint_left.mp (ht.1 (cover e) hc.1 g (F.right_subset hg.1.1) H)
      hc.2 hg.1.2
  exact H.symm ▸ hg.1.1

/-- On an active retained star, the rank-filtered actual leaf count is
bounded by the corresponding geometric clients of its covering side. -/
theorem RetainedStarCatalogue.low_count_le_coveredClients
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (f : E) (hf : f ∈ a) (hF : Sum.inl f ∈ B.stars) (hA : B.creditData.active t (Sum.inl f))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    ((B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => (ed (cover e.1)).card < 5)).card ≤
      (coveredGroupClients L c f (B.center (.inl f)) (b.filter (fun g => (ed g).card ≤ 4))).card := by
  classical
  let C := (B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => (ed (cover e.1)).card < 5)
  let Q := b.filter (fun g => (ed g).card ≤ 4)
  have hsub : C.image Subtype.val ⊆ coveredGroupClients L c f (B.center (.inl f)) Q := by
    intro ei hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨he₂,hRank⟩ := Finset.mem_filter.mp he
    have hLe : e.1 ∈ B.leafEdges (.inl f) hF := Finset.mem_image.mpr ⟨e,he₂,rfl⟩
    obtain ⟨hL,hLab⟩ := (B.mem_leafEdges _ _ _).mp hLe
    have hc' := hc e.1 hL (hLab.symm ▸ hA)
    have hB := B.chosen_cover_in_component F L c cover hedge hh hs ht f e.1 hf hLab hL hA hc'
    rw [L.covered_catalogue_clients_eq c B f hF Q]
    exact Finset.mem_filter.mpr ⟨hLe,Finset.mem_biUnion.mpr
      ⟨cover e.1,Finset.mem_filter.mpr ⟨hB,by omega⟩,hc'.2⟩⟩
  simpa [Finset.card_image_of_injective C Subtype.val_injective] using Finset.card_le_card hsub

#print axioms RetainedStarCatalogue.sum_pivotResidual_le_third
#print axioms RetainedStarCatalogue.chosen_cover_in_component
#print axioms RetainedStarCatalogue.low_count_le_coveredClients
end
end FKS
