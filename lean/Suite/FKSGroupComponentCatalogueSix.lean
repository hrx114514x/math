import Suite.FKSGroupComponentResidualStats
import Suite.FKSGroupComponentExceptional
import Suite.FKSGroupSecondSix

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}
variable {label : E → E ⊕ E}

def RetainedStarCatalogue.positiveSix
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t a : Finset E) : Prop :=
  ∃ f ∈ B.positivePivots rank t a, B.pivotLeafCount (fun _ => True) f=6

theorem RetainedStarCatalogue.positiveSix_star_data
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t a : Finset E)
    (H : B.positiveSix rank t a) :
    ∃ f ∈ a, ∃ X : Finset E, X.card=6 ∧
      (∀ e ∈ X, (ed e).card = 2 ∧ ed e = {B.center (.inl f),B.leaf e}) ∧
      (∀ e ∈ X, label e = Sum.inl f) ∧
      (∀ e ∈ t, B.center (.inl f) ∉ ed e) := by
  classical
  obtain ⟨f,hF,h6⟩ := H
  obtain ⟨hf,hpos⟩ := Finset.mem_filter.mp hF
  obtain ⟨hStar,hActive,_⟩ := B.pivotResidual_pos_data rank t f hpos
  let X := B.leafEdges (.inl f) hStar
  have hX6 : X.card=6 := by
    unfold X RetainedStarCatalogue.leafEdges
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rwa [B.pivotLeafCount_all f hStar] at h6
  refine ⟨f,hf,X,hX6,?_,?_,fun e he => (hActive e he).2⟩
  · intro e he
    obtain ⟨hLeaf,hLab⟩ := (B.mem_leafEdges _ _ _).mp he
    obtain ⟨hRank,hEdges⟩ := B.leaf_form e hLeaf
    rw [hLab] at hEdges
    exact ⟨hRank,hEdges.symm⟩
  · intro e he
    exact ((B.mem_leafEdges _ _ _).mp he).2

theorem rankList223_rank_sum (ed : E → Finset V) (side : Finset E) (hcard : side.card=3)
    (H : rankList223 ed side) : (∑ e ∈ side,(ed e).card)=7 := by
  classical
  obtain ⟨g,hg,h3,H⟩ := H
  have HE := Finset.sum_erase_add side (fun e => (ed e).card) hg
  have Hz : (∑ e ∈ side.erase g,(ed e).card) = 4 := by
    calc
      _ = ∑ _e ∈ side.erase g, (2:ℕ) := Finset.sum_congr rfl
        (fun e he => H e (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he).1)
      _ = _ := by simp [Finset.card_erase_of_mem hg,hcard,nsmul_eq_mul]
  rw [Hz] at HE
  change 4+(ed g).card = _ at HE
  rw [h3] at HE
  exact HE.symm

theorem ComponentFace.right_degree_sum (F : ComponentFace ed h s t a b) :
    (∑ e ∈ b,(blockers ed s e).card) = (componentLinks ed a b).card := by
  rw [← componentLinks_card_swap ed b a,componentLinks_card_left_degrees]
  apply Finset.sum_congr rfl
  intro e he
  rw [F.symm.left_blockers he]

/-- If the rank lists are both 223, the actual six-leaf charges cannot
exist in both orientations, with no assumptions about the residual
assignment beyond using the verified concrete catalogue. -/
theorem two_catalogue_positiveSix_excluded
    (F : ComponentFace ed h s t a b)
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (c d : E → Option V) (B : RetainedStarCatalogue ed (L.partLabel c))
    (D : RetainedStarCatalogue ed (R.partLabel d)) (rB rD : Finset E → E → ℕ)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (ha : a.card=3) (hb : b.card=3)
    (htree : a.card+b.card=(componentLinks ed a b).card+1)
    (haR : rankList223 ed a) (hSixA : D.positiveSix rD s b)
    (hbR : rankList223 ed b) (hSixB : B.positiveSix rB t a) :
    False := by
  obtain ⟨f,hfa,X,hX,hXform,hXlab,hXs⟩ := B.positiveSix_star_data rB t a hSixB
  obtain ⟨g,hgb,Y,hY,hYform,hYlab,hYs⟩ := D.positiveSix_star_data rD s b hSixA
  have HA := rankList223_rank_le ed a haR f hfa
  have HB := rankList223_rank_le ed b hbR g hgb
  have Har := rankList223_rank_sum ed a ha haR
  have Hbr := rankList223_rank_sum ed b hb hbR
  exact actual_two_six_stars_excluded ed h s t a b L R c d f g X Y
    (B.center (.inl f)) (D.center (.inl g)) B.leaf D.leaf hedge hh hs ht hli
    F.left_subset F.right_subset (F.left_union ▸ Finset.Subset.rfl) (F.right_union ▸ Finset.Subset.rfl)
    hfa hgb HA HB (by omega) (by omega) hXform hYform hXlab hYlab hXs hYs
    (by omega) (by omega)

/-- On a 222 versus 223 tree, all-rejected status excludes the positive
six-leaf charge from the 223 covering side. -/
theorem catalogue_positiveSix_222_223_excluded
    (F : ComponentFace ed h s t a b)
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (c : E → Option V) (B : RetainedStarCatalogue ed (L.partLabel c))
    (rB : Finset E → E → ℕ)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (ha : a.card=3) (hb : b.card=3)
    (htree : a.card+b.card=(componentLinks ed a b).card+1)
    (hstatus : componentAllRejected L R a b)
    (haR : rankList222 ed a) (hbR : rankList223 ed b)
    (hSixB : B.positiveSix rB t a) :
    False := by
  obtain ⟨f,hfa,X,hX,hXform,hXlab,hXs⟩ := B.positiveSix_star_data rB t a hSixB
  have Hrank := rankList223_rank_sum ed b hb hbR
  have Hdeg := F.right_degree_sum
  exact actual_second_six_star_excluded ed h s t a b L R c f X (B.center (.inl f)) B.leaf
    hedge hh hs ht hli F.left_subset F.right_subset (F.left_union ▸ Finset.Subset.rfl)
    (F.right_union ▸ Finset.Subset.rfl) hfa (haR f hfa) (by omega)
    (fun e he => (hXform e he).2) hXlab hXs hb Hrank (by omega) (hstatus.1 f hfa) hstatus.2

theorem actual_catalogues_three_side_certificate
    (F : ComponentFace ed h s t a b)
    (L : BlockerAssignment ed h s) (R : BlockerAssignment ed h t)
    (c d : E → Option V) (B : RetainedStarCatalogue ed (L.partLabel c))
    (D : RetainedStarCatalogue ed (R.partLabel d)) (rB rD : Finset E → E → ℕ)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (ha : a.card=3) (hb : b.card=3)
    (htree : a.card+b.card=(componentLinks ed a b).card+1)
    (PA : TripleDeficitClassification ed a rhoA (D.positiveSix rD s b))
    (PB : TripleDeficitClassification ed b rhoB (B.positiveSix rB t a)) :
    ThreeSideCertificate L R a b rhoA rhoB := by
  apply three_side_certificate_of_classifications L R PA PB
  · intro H h223A h6A h222B
    have Htree' : b.card+a.card=(componentLinks ed b a).card+1 := by
      rw [Nat.add_comm,componentLinks_card_swap ed b a]
      exact htree
    exact catalogue_positiveSix_222_223_excluded F.symm R L d D rD hedge hh ht hs hli
      hb ha Htree' ⟨H.2,H.1⟩ h222B h223A h6A
  · intro H h222A h223B h6B
    exact catalogue_positiveSix_222_223_excluded F L R c B rB hedge hh hs ht hli ha hb htree
      H h222A h223B h6B
  · intro h223A h6A h223B h6B
    exact two_catalogue_positiveSix_excluded F L R c d B D rB rD hedge hh hs ht hli
      ha hb htree h223A h6A h223B h6B

#print axioms RetainedStarCatalogue.positiveSix_star_data
#print axioms actual_catalogues_three_side_certificate
end
end FKS
