import Suite.FKSGroupGainSixDouble
import Suite.FKSGroupGainAdaptiveSieve
import Suite.FKSGroupGainActualAbsorb

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.gain_high_label_inl_iff
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e f : {e : E // e∈priceHigh h τ Finset.univ}) :
    A.gainHighLabel c e=Sum.inl f ↔ A.kept c e.1 ∧ A.pivot e.1=f.1 := by
  classical
  unfold TolerantSamplingDraw.gainHighLabel
  split
  · rename_i H
    simp only [Sum.inl.injEq,H,true_and,Subtype.ext_iff]
  · rename_i H
    simp only [reduceCtorEq,H,false_and]

/-- Bridge from exactly the upper account's live clipped catalogue
(not an independently chosen star) to graph-indexed original labels.
Its live cardinality is unchanged by forgetting the high subtype. -/
theorem gain_catalogue_to_clean_live_star
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (f : {e : E // e∈priceHigh h τ Finset.univ})
    (hf : f.1∈a)
    (B : RetainedStarCatalogue (fun e : {e : E // e∈priceHigh h τ Finset.univ}=>ed e.1)
      (A.gainHighLabel c))
    (hfB : Sum.inl f∈B.stars)
    (hActive : B.creditData.active (gainHighProject (priceHigh h τ Finset.univ) t) (Sum.inl f))
    (keep : {e : E // e∈priceHigh h τ Finset.univ}→Prop)
    (hClean : ∀ e,keep e→e.1∈T.active ∧ lowInterference ed h τ t e.1≤σ*τ)
    (hPost : ∀ e,B.isLeaf e→A.gainHighLabel c e=Sum.inl f→keep e→
      (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.1},h u)≤(∑ u∈s,h u)+σ*τ)
    (hR : (ed f.1).card<((B.star ⟨Sum.inl f,hfB⟩).two.subtype
      (fun e => e∉B.gainStarDrop ⟨Sum.inl f,hfB⟩ keep)).card) :
    ∃ K : GainLiveStar C A T c,
      K.pivot=f.1 ∧ K.live.card=((B.star ⟨Sum.inl f,hfB⟩).two.subtype
        (fun e => e∉B.gainStarDrop ⟨Sum.inl f,hfB⟩ keep)).card := by
  classical
  let H := priceHigh h τ Finset.univ
  let U := (Finset.univ : Finset ↥H).filter
    (fun e=>B.isLeaf e ∧ A.gainHighLabel c e=Sum.inl f ∧ keep e)
  let X : Finset E := U.image Subtype.val
  have HX : X.card=((B.star ⟨Sum.inl f,hfB⟩).two.subtype
      (fun e => e∉B.gainStarDrop ⟨Sum.inl f,hfB⟩ keep)).card := by
    dsimp only [X]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact (B.gainStarLive_card ⟨Sum.inl f,hfB⟩ keep).symm
  let center := B.center (Sum.inl f)
  let leaf (e : E) : V := if he : e∈H then B.leaf ⟨e,he⟩ else center
  have hX (e : E) (he : e∈X) :
      e∈H ∧ ∃ e' : ↥H,e'.1=e ∧ B.isLeaf e' ∧ A.gainHighLabel c e'=Sum.inl f ∧ keep e' := by
    obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
    exact ⟨e'.2,e',rfl,(Finset.mem_filter.mp he').2⟩
  refine ⟨⟨f.1,X,center,leaf,hf,(by rwa [HX]),?_,?_,?_,?_,?_⟩,rfl,HX⟩
  · intro e he
    obtain ⟨hH,e',rfl,hE,hl,hk⟩ := hX e he
    have He := B.leaf_form e' hE
    rw [hl] at He
    exact ⟨He.1,by simpa only [leaf,dif_pos hH,center] using He.2.symm⟩
  · intro e he
    obtain ⟨hH,e',rfl,hE,hl,hk⟩ := hX e he
    exact (A.gain_high_label_inl_iff c e' f).mp hl
  · intro e he
    obtain ⟨hH,e',rfl,hE,hl,hk⟩ := hX e he
    exact hClean e' hk
  · intro e he
    obtain ⟨hH,e',rfl,hE,hl,hk⟩ := hX e he
    exact hPost e' hE hl hk
  · intro g hg
    have hG : g∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2⟩
    have H := (gainHighProject_mem (priceHigh h τ Finset.univ) t ⟨g,hG⟩).mpr (Finset.mem_filter.mp hg).1
    exact (hActive ⟨g,hG⟩ H).2

#print axioms gain_catalogue_to_clean_live_star
end
end FKS
