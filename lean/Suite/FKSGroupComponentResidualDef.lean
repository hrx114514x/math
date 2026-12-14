import Suite.FKSRetainBudgetCatalogueSum
import Suite.FKSGroupComponentActiveZero
import Suite.FKSRetainBudgetStarResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}
variable {label : E → E ⊕ E}

def RetainedStarCatalogue.residualAt
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t : Finset E) (l : E ⊕ E)
    : ℝ := open Classical in
  if hl : l ∈ B.stars then
    if B.creditData.active t l then
      (B.star ⟨l,hl⟩).localResidual (fun e => rank t e.1) (B.double t l).isSome
    else 0
  else 0

def RetainedStarCatalogue.pivotResidual
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t : Finset E) (f : E) :
    ℝ := B.residualAt rank t (.inl f)

theorem RetainedStarCatalogue.sum_pivotResidual_star_rejected_zero
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (rank : Finset E → E → ℕ)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (ha : a.card = 1) (hR : ∀ g ∈ b, h (L.pivot g) < 2*loss ed s h g) :
    (∑ f ∈ a,B.pivotResidual rank t f) = 0 := by
  classical
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp ha
  rw [hf,Finset.sum_singleton]
  unfold RetainedStarCatalogue.pivotResidual RetainedStarCatalogue.residualAt
  split
  next H =>
    rw [if_neg]
    intro HA
    have hN : (B.star ⟨Sum.inl f,H⟩).two.Nonempty :=
      Finset.card_pos.mp (by have Hn := (B.star ⟨Sum.inl f,H⟩).large_enough; omega)
    obtain ⟨u,hu⟩ := hN
    have hLeaf : u.1 ∈ B.leafEdges (.inl f) H := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    obtain ⟨hIS,hLab⟩ := (B.mem_leafEdges _ _ _).mp hLeaf
    have hForm := (B.leaf_form u.1 hIS).2.symm
    rw [hLab] at hForm
    exact F.rejected_star_no_active_client L c (B.center (.inl f)) (B.leaf u.1)
      hf hedge hh hs ht hR hLab hForm (fun g hg => (HA g hg).2)
  next => rfl

#print axioms RetainedStarCatalogue.sum_pivotResidual_star_rejected_zero
end
end FKS
