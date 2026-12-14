import Suite.FKSGroupComponentResidualCounts
import Suite.FKSGroupComponentResidualForest
import Suite.FKSRetainBudgetDoublePigeon

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

/-- A covering side with at most three physical two-edges pays no
residual charge. The exact q≤p+1 count leaves only four leaves; then
the actual double-cover exception is forced by pigeonhole. -/
theorem RetainedStarCatalogue.sum_pivotResidual_three_twos_zero
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hb : b.card ≤ 3) (hbr : ∀ e ∈ b, (ed e).card=2)
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    (∑ f ∈ a,B.pivotResidual (fun _ e => (ed (cover e)).card) t f) = 0 := by
  classical
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  change ∑ f ∈ a,B.pivotResidual rank t f = 0
  apply Finset.sum_eq_zero
  intro f hf
  by_contra H
  have Hp := lt_of_le_of_ne (B.pivotResidual_nonneg rank t f) (Ne.symm H)
  obtain ⟨hF,hA,HE⟩ := B.pivotResidual_pos_data rank t f Hp
  let S := B.star ⟨Sum.inl f,hF⟩
  have hcover (e : E) (he : e ∈ B.leafEdges (.inl f) hF) :
      cover e ∈ b ∧ B.leaf e ∈ ed (cover e) := by
    obtain ⟨hLeaf,hLab⟩ := (B.mem_leafEdges _ _ _).mp he
    have H := hc e hLeaf (hLab.symm ▸ hA)
    exact ⟨B.chosen_cover_in_component F L c cover hedge hh hs ht f e hf hLab hLeaf hA H,H.2⟩
  have HQ : b.filter (fun g => (ed g).card=2) = b := by
    apply Finset.filter_eq_self.mpr
    exact hbr
  have HS : S.two.filter (fun e => (ed (cover e.1)).card=2) = S.two := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact hbr _ (hcover e.1 (Finset.mem_image.mpr ⟨e,he,rfl⟩)).1
  have Hq := B.active_two_rank_cover_bound F L c cover hedge hh hs ht hli f hf hF hA hc
  dsimp only at Hq
  change (S.two.filter (fun e => (ed (cover e.1)).card=2)).card ≤ _ at Hq
  rw [HQ,HS] at Hq
  have h4 : S.two.card=4 := by
    have hq : S.two.card ≤ b.card+1 := le_trans Hq (min_le_right _ _)
    have hmin := S.large_enough
    omega
  have hDouble := B.four_leaves_force_double (.inl f) hF h4 t b F.right_subset hb hbr cover hcover
  rw [HE] at Hp
  change 0 < S.localResidual (fun e => rank t e.1) (B.double t (.inl f)).isSome at Hp
  rw [ActualStarPartition.localResidual,if_pos h4,fourChoice,if_pos (Or.inl hDouble)] at Hp
  exact (lt_irrefl 0) Hp

#print axioms RetainedStarCatalogue.sum_pivotResidual_three_twos_zero
end
end FKS
