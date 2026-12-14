import Suite.FKSGroupGainCleanLargeActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

/-- With two different sampled blocking edges, both points of an
actually two-point edge are already covered. -/
theorem gain_two_vertex_degree_covers_all (ed : E→Finset V) (t : Finset E) (f : E)
    (ht : Matching ed t) (hr : (ed f).card=2) (hd : 2≤(blockers ed t f).card)
    (v : V) (hv : v∈ed f) : ∃ g∈t,v∈ed g := by
  classical
  by_contra H
  push_neg at H
  have hOne : (blockers ed t f).card≤1 := by
    apply Finset.card_le_one.mpr
    intro e he g hg
    obtain ⟨het,heD⟩ := Finset.mem_filter.mp he
    obtain ⟨hgt,hgD⟩ := Finset.mem_filter.mp hg
    obtain ⟨w,hw⟩ := Finset.not_disjoint_iff_nonempty_inter.mp heD
    obtain ⟨u,hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hgD
    obtain ⟨hwf,hwe⟩ := Finset.mem_inter.mp hw
    obtain ⟨huf,hug⟩ := Finset.mem_inter.mp hu
    have hCard : ((ed f).erase v).card=1 := by rw [Finset.card_erase_of_mem hv,hr]
    have hwv : w≠v := fun H' => H e het (H' ▸ hwe)
    have huv : u≠v := fun H' => H g hgt (H' ▸ hug)
    have Hw : w=u := Finset.card_le_one.mp hCard.le _ (Finset.mem_erase.mpr ⟨hwv,hwf⟩) _
      (Finset.mem_erase.mpr ⟨huv,huf⟩)
    by_contra Hne
    exact Finset.disjoint_left.mp (ht e het g hgt Hne) hwe (Hw.symm ▸ hug)
  omega

/-- No pure residual can be charged to a rank-two sampled pivot of
degree at least two, even in a dirty component. The center lies on
that pivot, and both pivot points are covered by the opposing high
matching, preventing catalogue activation. -/
theorem gain_dirty_rank_two_nonleaf_residual_zero
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (f : GainHighLabelType h τ) (hf : Sum.inl f∈B.stars)
    (keep : GainHighLabelType h τ→Prop) (cover : GainHighLabelType h τ→GainHighLabelType h τ)
    (ht : Matching ed t) (hRank : (ed f.1).card=2)
    (hd : 2≤(blockers ed (priceHigh h τ t) f.1).card)
    (hi : Function.Injective ed) :
    B.gainLiveResidual keep (gainHighProject (priceHigh h τ Finset.univ) t) cover ⟨Sum.inl f,hf⟩=0 := by
  classical
  let j : {c // c∈B.stars} := ⟨Sum.inl f,hf⟩
  let H := priceHigh h τ Finset.univ
  let t' := gainHighProject H t
  have hn := B.gainLiveResidual_nonneg keep t' cover j
  by_contra HZ
  have Hpos := lt_of_le_of_ne hn (Ne.symm HZ)
  have HP := B.gainLiveLow_rate keep t' cover j Hpos
  let F := B.gainLiveLow keep cover j
  let X : Finset E := F.image Subtype.val
  let v := B.center (Sum.inl f)
  let leaf (e : E) : V := if he : e∈H then B.leaf ⟨e,he⟩ else v
  have hX : 4≤X.card := by
    dsimp only [X]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact HP.2.1
  have hE (e : E) (he : e∈X) : ed e={v,leaf e} := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,hL,hEq,_,_⟩ := Finset.mem_filter.mp hq
    have HE := (B.leaf_form q hL).2
    change A.gainHighLabel c q=Sum.inl f at hEq
    rw [hEq] at HE
    dsimp only [leaf]
    have HQ : q.1∈H := q.2
    rw [dif_pos HQ]
    exact HE.symm
  have hKept (e : E) (he : e∈X) : A.kept c e ∧ A.pivot e=f.1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,_,hEq,_,_⟩ := Finset.mem_filter.mp hq
    exact (A.gain_high_label_inl_iff c q f).mp hEq
  have hC := A.gain_retained_center_on_small_pivot c f.1 X v leaf hi (by omega) hE hKept
  obtain ⟨g,hg,hvg⟩ := gain_two_vertex_degree_covers_all ed (priceHigh h τ t) f.1
    (matching_subset (Finset.filter_subset _ _) ht) hRank hd v hC
  have hG : g∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2⟩
  let q : GainHighLabelType h τ := ⟨g,hG⟩
  have hQ : q∈t' := (gainHighProject_mem H t q).mpr (Finset.mem_filter.mp hg).1
  exact (HP.1 q hQ).2 hvg

#print axioms gain_dirty_rank_two_nonleaf_residual_zero
end
end FKS
