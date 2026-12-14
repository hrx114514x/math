import Suite.FKSGroupGainCatalogueClean
import Suite.FKSGroupGainForestFee
import Suite.FKSGroupGainLargeMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

abbrev GainHighLabelType (h : E→ℝ) (τ : ℝ) := {e : E // e∈priceHigh h τ Finset.univ}

theorem gain_catalogue_cover_in_component
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (f e : GainHighLabelType h τ) (hf : f.1∈a)
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (ht : Matching ed t)
    (hA : B.creditData.active (gainHighProject (priceHigh h τ Finset.univ) t) (Sum.inl f))
    (hL : B.isLeaf e) (hLabel : A.gainHighLabel c e=Sum.inl f)
    (hET : e.1∈T.active) (hLow : lowInterference ed h τ t e.1≤σ*τ)
    (hPost : (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u)≤(∑ u∈s,h u)+σ*τ)
    (g : GainHighLabelType h τ) (hg : g.1∈t) (hv : B.leaf e∈ed g.1) : g.1∈b := by
  have hMiss (q : E) (hq : q∈priceHigh h τ t) : B.center (Sum.inl f)∉ed q := by
    have hQ : q∈priceHigh h τ Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
    have HQ := (gainHighProject_mem _ _ ⟨q,hQ⟩).mpr (Finset.mem_filter.mp hq).1
    exact (hA ⟨q,hQ⟩ HQ).2
  have hF := B.leaf_form e hL
  rw [hLabel] at hF
  have hK := (A.gain_high_label_inl_iff c e f).mp hLabel
  obtain ⟨k,hkb,_,hkv⟩ := C.retained_leaf_cover A T c f.1 e.1 (B.center (Sum.inl f)) (B.leaf e)
    hf ht hF.2.symm hK.1 hK.2 hET hLow hMiss hPost
  have hEq : g.1=k := by
    by_contra H
    exact Finset.disjoint_left.mp (ht g.1 hg k (Finset.mem_filter.mp (C.right hkb)).1 H) hv hkv
  exact hEq.symm ▸ hkb

/-- A true tested component's residual: projected catalogue, actual
low-deletion predicate, and chosen geometric cover all refer to the
same original matchings. Uses no unproved cover-locality premise. -/
theorem GainCleanComponent.actual_catalogue_forest_fee
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (B : RetainedStarCatalogue (fun e : GainHighLabelType h τ=>ed e.1) (A.gainHighLabel c))
    (J : Finset {k // k∈B.stars}) (keep : GainHighLabelType h τ→Prop)
    (cover : GainHighLabelType h τ→GainHighLabelType h τ)
    (hJ : ∀ j∈J,∃ f : GainHighLabelType h τ,f.1∈a ∧ j.1=Sum.inl f)
    (hKeep : ∀ e,keep e→e.1∈T.active ∧ lowInterference ed h τ t e.1≤σ*τ)
    (hPost : ∀ j∈J,∀ e,B.isLeaf e → A.gainHighLabel c e=j.1 → keep e→
      (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u)≤(∑ u∈s,h u)+σ*τ)
    (hCover : ∀ e,B.isLeaf e→keep e→B.creditData.active
      (gainHighProject (priceHigh h τ Finset.univ) t) (A.gainHighLabel c e) →
      (cover e).1∈t ∧ B.leaf e∈ed (cover e).1) :
    (∑ j∈J,B.gainLiveResidual keep (gainHighProject (priceHigh h τ Finset.univ) t) cover j)≤
      ∑ f∈b,componentSideFee (ed f).card := by
  classical
  let H := priceHigh h τ Finset.univ
  let ed' (e : GainHighLabelType h τ) := ed e.1
  have hLI : LinearIndependent ℝ (fun e : GainHighLabelType h τ=>fun v : V=>incidence ed' v e) :=
    hli.comp _ Subtype.val_injective
  have HU := B.gainLiveResidual_forest_fee keep (gainHighProject H t) (gainHighProject H b)
    cover J hLI ?_
  · have HE : (∑ f∈gainHighProject H b,componentSideFee (ed f.1).card)=
      ∑ f∈b,componentSideFee (ed f).card := by
      classical
      unfold gainHighProject
      exact Finset.sum_subtype_of_mem (fun e : E => componentSideFee (ed e).card)
        (fun _ he=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right he)).2⟩)
    exact HU.trans_eq HE
  · intro j hj hActive e hLeaf hLab hK
    obtain ⟨f,hfa,heq⟩ := hJ j hj
    have E1 : A.gainHighLabel c e=Sum.inl f := hLab.trans heq
    have HCov := hCover e hLeaf hK (hLab.symm ▸ hActive)
    have HC := gain_catalogue_cover_in_component C A T c f e hfa B ht (heq ▸ hActive)
      hLeaf E1 (hKeep e hK).1 (hKeep e hK).2 (hPost j hj e hLeaf hLab hK) (cover e) HCov.1 HCov.2
    exact ⟨(gainHighProject_mem H b (cover e)).mpr HC,HCov.2⟩

#print axioms GainCleanComponent.actual_catalogue_forest_fee
end
end FKS
