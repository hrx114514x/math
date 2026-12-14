import Suite.FKSRetainBudgetCoverageCount

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}

theorem RetainedStarCatalogue.two_leaves_distinct (B : RetainedStarCatalogue ed label)
    (e f : E) (he : B.isLeaf e) (hf : B.isLeaf f)
    (same : label e = label f) (hne : e ≠ f) :
    B.leaf e ≠ B.leaf f := by
  intro H
  obtain ⟨he',eh⟩ := he
  obtain ⟨hf',fh⟩ := hf
  have hc : B.center (label e) = B.center (label f) := congrArg B.center same
  have he'' : ({B.center (label e), B.leaf e} : Finset V) = ed e :=
    (B.leaf_form e ⟨he',eh⟩).2
  have hf'' : ({B.center (label f), B.leaf f} : Finset V) = ed f :=
    (B.leaf_form f ⟨hf',fh⟩).2
  let U := B.star ⟨label e,he'⟩
  let g : {x : E // label x = label e} := ⟨f,same.symm⟩
  have Hg : g ∈ U.two := U.mem_two_iff g |>.mpr (B.leaf_form f ⟨hf',fh⟩).1
  have HgLeaf : U.leaf g = B.leaf f := by
    have Hep := (U.two_form g Hg).2
    have hcn : U.center = B.center (label f) := by
      rw [← hc,RetainedStarCatalogue.center,dif_pos he']
    rw [hcn,← hf''] at Hep
    have Hn₁ : U.leaf g ≠ B.center (label f) := by
      intro Hbad
      rw [Hbad] at Hep
      have I := congrArg Finset.card ((U.two_form g Hg).2)
      rw [hcn,Hbad,(U.two_form g Hg).1] at I
      simp at I
    have Hn₂ : B.leaf f ≠ B.center (label f) := by
      intro Hbad
      rw [Hbad] at hf''
      have I := congrArg Finset.card hf''
      rw [(B.leaf_form f ⟨hf',fh⟩).1] at I
      simp at I
    exact leaf_of_actual_pair_unique _ _ _ Hn₁ Hn₂ Hep
  have HeLeaf : U.leaf ⟨e,rfl⟩ = B.leaf e := by
    rw [RetainedStarCatalogue.leaf,dif_pos he']
  have Hsub : (⟨e,rfl⟩ : {x : E // label x = label e}) = g :=
    U.leaf_inj eh Hg (HeLeaf.trans (H.trans HgLeaf.symm))
  exact hne (congrArg Subtype.val Hsub)

theorem RetainedStarCatalogue.four_leaves_force_double
    (B : RetainedStarCatalogue ed label) (c : C) (hc : c ∈ B.stars)
    (h4 : (B.star ⟨c,hc⟩).two.card = 4)
    (t side : Finset E) (hs : side ⊆ t) (hside : side.card ≤ 3)
    (hr : ∀ g ∈ side, (ed g).card = 2) (cover : E → E)
    (hcover : ∀ e ∈ B.leafEdges c hc, cover e ∈ side ∧ B.leaf e ∈ ed (cover e)) :
    (B.double t c).isSome = true := by
  classical
  apply (B.double_iff t c).mpr
  by_contra H
  have inj : Set.InjOn cover (B.leafEdges c hc : Set E) := by
    intro e he f hf same
    by_contra hn
    obtain ⟨le,ce⟩ := (B.mem_leafEdges c hc e).mp he
    obtain ⟨lf,cf⟩ := (B.mem_leafEdges c hc f).mp hf
    obtain ⟨hh,hp⟩ := hcover e he
    obtain ⟨_,hq⟩ := hcover f hf
    exact H ⟨cover e,⟨hc,h4⟩,hs hh,hr _ hh,e,f,le,lf,ce,cf,hp,same.symm ▸ hq,
      B.two_leaves_distinct e f le lf (ce.trans cf.symm) hn⟩
  have hc4 : (B.leafEdges c hc).card = 4 := by
    unfold RetainedStarCatalogue.leafEdges
    rw [Finset.card_image_of_injective _ Subtype.val_injective,h4]
  have hh : (B.leafEdges c hc).image cover ⊆ side := by
    intro g hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact (hcover _ hu).1
  have ht := Finset.card_le_card hh
  rw [Finset.card_image_of_injOn inj,hc4] at ht
  omega

#print axioms RetainedStarCatalogue.two_leaves_distinct
#print axioms RetainedStarCatalogue.four_leaves_force_double
end
end FKS
