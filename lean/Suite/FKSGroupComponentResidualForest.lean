import Suite.FKSGroupComponentResidualBasic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {label : E → E ⊕ E}

theorem RetainedStarCatalogue.pivotResidual_pos_data
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t : Finset E) (f : E)
    (H : 0 < B.pivotResidual rank t f) :
    ∃ hf : Sum.inl f ∈ B.stars, B.creditData.active t (.inl f) ∧
      B.pivotResidual rank t f =
        (B.star ⟨Sum.inl f,hf⟩).localResidual (fun e => rank t e.1) (B.double t (.inl f)).isSome := by
  classical
  by_cases Hf : Sum.inl f ∈ B.stars
  · by_cases Ha : B.creditData.active t (.inl f)
    · exact ⟨Hf,Ha,by simp [RetainedStarCatalogue.pivotResidual,RetainedStarCatalogue.residualAt,Hf,Ha]⟩
    · simp [RetainedStarCatalogue.pivotResidual,RetainedStarCatalogue.residualAt,Hf,Ha] at H
  · simp [RetainedStarCatalogue.pivotResidual,RetainedStarCatalogue.residualAt,Hf] at H

theorem ActualStarPartition.localResidual_congr_two
    {F : Type} [DecidableEq F] [Fintype F] {edges : F → Finset V}
    (S : ActualStarPartition edges) (u v : F → ℕ) (d : Bool)
    (H : ∀ e ∈ S.two, u e = v e) : S.localResidual u d = S.localResidual v d := by
  classical
  have filt (p : ℕ → Prop) [DecidablePred p] :
      S.two.filter (fun e => p (u e)) = S.two.filter (fun e => p (v e)) := by
    ext e
    by_cases he : e ∈ S.two <;> simp [he,H e]
  have hi : (∀ e ∈ S.two, 4 ≤ u e) ↔ ∀ e ∈ S.two, 4 ≤ v e := by
    constructor <;> intro K e he
    · rw [← H e he]; exact K e he
    · rw [H e he]; exact K e he
  unfold ActualStarPartition.localResidual
  by_cases hf : S.two.card=4
  · rw [if_pos hf,if_pos hf,fourChoice,fourChoice,filt (fun n => n<5)]
    simp_rw [hi]
  · rw [if_neg hf,if_neg hf,filt (fun n => n=2),filt (fun n => n<5)]

/-- Lower-order cover-list estimate for an actual singleton covering side. -/
theorem RetainedStarCatalogue.sum_pivotResidual_single_cover
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hb : b.card=1)
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    (∑ f ∈ a,B.pivotResidual (fun _ e => (ed (cover e)).card) t f) = 0 := by
  classical
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hb
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  change ∑ f ∈ a,B.pivotResidual rank t f = 0
  apply Finset.sum_eq_zero
  intro f hf
  have nn := B.pivotResidual_nonneg rank t f
  by_contra H
  have Hpos := lt_of_le_of_ne nn (Ne.symm H)
  obtain ⟨hF,hA,HE⟩ := B.pivotResidual_pos_data rank t f Hpos
  let S := B.star ⟨Sum.inl f,hF⟩
  let d := (B.double t (Sum.inl f)).isSome
  have hl (u : {e : E // L.partLabel c e = Sum.inl f}) (hu : u ∈ S.two) :
      cover u.1 = g ∧ S.leaf u ∈ ed g := by
    have hE : u.1 ∈ B.leafEdges (.inl f) hF := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    obtain ⟨hLeaf,hLab⟩ := (B.mem_leafEdges _ _ _).mp hE
    have hc' := hc u.1 hLeaf (hLab.symm ▸ hA)
    have Hmem := B.chosen_cover_in_component F L c cover hedge hh hs ht f u.1 hf hLab hLeaf hA hc'
    rw [hg,Finset.mem_singleton] at Hmem
    have hl' := B.leaf_at_label (.inl f) hF u
    exact ⟨Hmem,by simpa only [Hmem,hl'] using hc'.2⟩
  change B.pivotResidual rank t f = S.localResidual (fun e => rank t e.1) d at HE
  have Hcong := S.localResidual_congr_two (fun e => rank t e.1) (fun _ => (ed g).card) d
    (fun u hu => by simp [rank,(hl u hu).1])
  rw [HE,Hcong,S.localResidual_single_cover ed g (fun e he => (hl e he).2) d] at Hpos
  exact (lt_irrefl 0) Hpos

/-- Actual covering-side linear forest budget. Positive residuals are
exactly the pivots passed to the disjoint incidence budget. -/
theorem RetainedStarCatalogue.pivotResidual_fee_bound
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    (∑ f ∈ a,B.pivotResidual (fun _ e => (ed (cover e)).card) t f) ≤
      ∑ g ∈ b,componentSideFee (ed g).card := by
  classical
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  let ρ := B.pivotResidual rank t
  let P := a.filter (fun f => 0 < ρ f)
  let center := fun f => B.center (Sum.inl f)
  let Q := b.filter (fun e => (ed e).card ≤ 4)
  let C := fun f => coveredGroupClients L c f (center f) Q
  have HC (f : E) (hf : f ∈ P) :
      4 ≤ (C f).card ∧ ρ f ≤ (((C f).card:ℝ)-1)/42 := by
    obtain ⟨hfA,hpos⟩ := Finset.mem_filter.mp hf
    obtain ⟨hF,hAct,HE⟩ := B.pivotResidual_pos_data rank t f hpos
    have Hp := hpos
    change 0 < B.pivotResidual rank t f at Hp
    rw [HE] at Hp
    have H := (B.star ⟨Sum.inl f,hF⟩).localResidual_forest_rate
      (fun e => rank t e.1) (B.double t (.inl f)).isSome Hp
    have Hm := B.low_count_le_coveredClients F L c cover hedge hh hs ht f hfA hF hAct hc
    refine ⟨le_trans H.1 Hm,?_⟩
    change B.pivotResidual rank t f ≤ ((C f).card-1:ℝ)/42
    rw [HE]
    refine H.2.trans ?_
    exact div_le_div_of_nonneg_right (by
      have R : ((Finset.card ((B.star ⟨Sum.inl f,hF⟩).two.filter
        (fun e => (ed (cover e.1)).card < 5))):ℝ) ≤ ((C f).card:ℝ) := by exact_mod_cast Hm
      linarith only [R]) (by norm_num)
  have Hres := actual_component_coverlist_first L c P b center ρ hli
    (fun f hf => show (C f).Nonempty from Finset.card_pos.mp (by have H := (HC f hf).1; omega))
    (fun f hf => (HC f hf).2)
  have Hpos : (∑ f ∈ P,ρ f) = ∑ f ∈ a,ρ f := by
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases H : 0<ρ f
    · simp [H]
    · have H0 := le_antisymm (le_of_not_gt H) (B.pivotResidual_nonneg rank t f)
      simp [H,H0]
  change (∑ f ∈ a, ρ f) ≤ _
  rw [← Hpos]
  apply Hres.trans_eq
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g hg
  rfl

#print axioms RetainedStarCatalogue.sum_pivotResidual_single_cover
#print axioms RetainedStarCatalogue.pivotResidual_fee_bound
end
end FKS
