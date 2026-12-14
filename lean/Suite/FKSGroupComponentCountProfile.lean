import Suite.FKSGroupComponentResidualStats

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

theorem RetainedStarCatalogue.positive_pivot_cover_count_profile
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e))
    (f : E) (hf : f ∈ a)
    (hpos : 0 < B.pivotResidual (fun (_ : Finset E) e => (ed (cover e)).card) t f) :
    let ell := B.pivotLeafCount (fun _ => True) f
    let m := B.pivotLeafCount (fun e => (ed (cover e)).card < 5) f
    let q := B.pivotLeafCount (fun e => (ed (cover e)).card = 2) f
    let p := (b.filter (fun g => (ed g).card = 2)).card
    (m ≤ ∑ g ∈ b.filter (fun g => (ed g).card ≤ 4),(ed g).card) ∧
    q ≤ 2*p ∧ q ≤ p+1 ∧
    ell ≤ q + ∑ g ∈ b.filter (fun g => (ed g).card ≠ 2),(ed g).card ∧
    ((∀ g ∈ b, (ed g).card ≤ 4) → ell=m) := by
  classical
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  obtain ⟨hF,hA,HE⟩ := B.pivotResidual_pos_data rank t f hpos
  let S := B.star ⟨Sum.inl f,hF⟩
  have hcover (u : {e : E // L.partLabel c e = Sum.inl f}) (hu : u ∈ S.two) :
      cover u.1 ∈ b ∧ S.leaf u ∈ ed (cover u.1) := by
    have He : u.1 ∈ B.leafEdges (.inl f) hF := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    obtain ⟨hLeaf,hLab⟩ := (B.mem_leafEdges _ _ _).mp He
    have HH := hc u.1 hLeaf (hLab.symm ▸ hA)
    exact ⟨B.chosen_cover_in_component F L c cover hedge hh hs ht f u.1 hf hLab hLeaf hA HH,
      (B.leaf_at_label (.inl f) hF u) ▸ HH.2⟩
  intro ell m q p
  have Heq : ell = S.two.card := by simp [ell,RetainedStarCatalogue.pivotLeafCount,hF,S]
  have Hm : m = (S.two.filter (fun e => (ed (cover e.1)).card < 5)).card := by
    exact B.pivotLeafCount_eq_filter (fun e => (ed (cover e)).card < 5) f hF
  have Hq : q = (S.two.filter (fun e => (ed (cover e.1)).card=2)).card := by
    exact B.pivotLeafCount_eq_filter (fun e => (ed (cover e)).card = 2) f hF
  have Plow := S.cover_rank_count ed b (fun e => cover e.1) (fun e => (ed e).card≤4) hcover
  have Pother := S.cover_rank_count ed b (fun e => cover e.1) (fun e => (ed e).card≠2) hcover
  have Ptwo := B.active_two_rank_cover_bound F L c cover hedge hh hs ht hli f hf hF hA hc
  have Hsum := Finset.filter_card_add_filter_neg_card_eq_card
    (s := S.two) (fun e => (ed (cover e.1)).card = 2)
  rw [Heq,Hm,Hq]
  refine ⟨by simpa only [Nat.lt_succ_iff] using Plow,
    le_trans Ptwo (min_le_left _ _),le_trans Ptwo (min_le_right _ _),?_,?_⟩
  · have H := Hsum.symm.trans_le (Nat.add_le_add_left Pother
        ((S.two.filter (fun e => (ed (cover e.1)).card = 2)).card))
    exact H
  · intro H
    congr 1
    symm
    apply Finset.filter_eq_self.mpr
    intro e he
    exact Nat.lt_succ_iff.mpr (H _ (hcover e he).1)

#print axioms RetainedStarCatalogue.positive_pivot_cover_count_profile
end
end FKS
