import Suite.FKSGroupGainCleanCover
import Suite.FKSGroupGainSixCoverArithmetic

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- Actual robust six-leaf exclusion on a clean rejected 222×223
tree. Uses the non-deleted retained leaves in the original matchings,
their true unique covers after flipping, and the strict .47τ gap. -/
theorem GainCleanComponent.mixed_six_leaf_exclusion
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (f : E) (X : Finset E) (center : V) (leaf : E→V)
    (hInj : Function.Injective ed) (ht : Matching ed t)
    (hf : f∈a) (hSmall : (ed f).card=2) (h6 : 6≤X.card)
    (hForm : ∀ e∈X,ed e={center,leaf e})
    (hKeep : ∀ e∈X,A.kept c e ∧ A.pivot e=f)
    (hT : ∀ e∈X,e∈T.active ∧ lowInterference ed h τ t e≤σ*τ)
    (hPost : ∀ e∈X,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u)≤(∑ u∈s,h u)+σ*τ)
    (hMiss : ∀ g∈priceHigh h τ t,center∉ed g)
    (hb3 : b.card=3) (hRank : (∑ g∈b,(ed g).card)=7)
    (hDegree : (∑ g∈b,(blockers ed (priceHigh h τ s) g).card)=5)
    (hFU : T.usable f) (hFR : ℓ*τ<T.offset f)
    (hBU : ∀ g∈b,A.usable g) (hBR : ∀ g∈b,ℓ*τ<A.offset g) : False := by
  classical
  have hc := A.gain_retained_center_on_small_pivot c f X center leaf hInj (by omega) hForm hKeep
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp
    (show ((ed f).erase center).card=1 by rw [Finset.card_erase_of_mem hc,hSmall])
  have hfForm : ed f={center,w} := by rw [← Finset.insert_erase hc,hw]
  have hSingM (e : E) : Matching ed ({e}:Finset E) := by
    intro p hp q hq hne
    exact (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
  have hTF := T.insertion_test {f} (Finset.singleton_subset_iff.mpr hFU.1) (by simp) (hSingM f)
  obtain ⟨g,hgH,hgU,_⟩ := missing_center_single_cover ed h τ σ t f center w hfForm T.τpos
    (T.σsmall.trans_lt (by norm_num)) (T.price_high f hFU.1) T.inhabitedEdges ht hMiss hFU.2 hTF
  have hfblk : g∈blockers ed (priceHigh h τ t) f := by simp [hgU]
  have hgb : g∈b := C.backwardClosed (Finset.mem_biUnion.mpr ⟨f,hf,hfblk⟩)
  have hfg : f∈blockers ed (priceHigh h τ s) g := Finset.mem_filter.mpr
    ⟨C.left hf,fun HD=>(Finset.mem_filter.mp hfblk).2 HD.symm⟩
  have Hpivot := (T.pivot_spec f hFU).1
  rw [hgU,Finset.mem_singleton] at Hpivot
  have hflt : h f<h g/2 := by
    unfold TolerantSamplingDraw.offset loss at hFR
    rw [hgU,Finset.sum_singleton,Hpivot] at hFR
    linarith only [hFR,mul_nonneg T.ℓnonneg T.τpos.le]
  have hleaf (j : E) (hjb : j∈b) (hdeg : (blockers ed (priceHigh h τ s) j).card=1)
      (r : E) (hr : r∈blockers ed (priceHigh h τ s) j) : h j≤h r+2*σ*τ := by
    have HB : blockers ed (priceHigh h τ s) j={r} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) (by simp [hdeg])).symm
    have HI := A.insertion_test {j} (Finset.singleton_subset_iff.mpr (hBU j hjb).1) (by simp) (hSingM j)
    have HLoss := approximate_insertion_loss_bound ed h s {j} A.inhabitedEdges (σ*τ) HI
    simp only [Finset.sum_singleton,Finset.singleton_biUnion] at HLoss
    have H := weight_blockers_high_low ed h τ s j
    unfold loss at H
    rw [HB,Finset.sum_singleton] at H
    linarith only [H,HLoss,(hBU j hjb).2]
  have hdegG : 2≤(blockers ed (priceHigh h τ s) g).card := by
    by_contra! H
    have H₁ := Finset.card_pos.mpr ⟨f,hfg⟩
    have H₂ := hleaf g hgb (by omega) f hfg
    have hgPrice := (Finset.mem_filter.mp hgH).2
    have HS := mul_le_mul_of_nonneg_right A.σsmall A.τpos.le
    linarith only [H₂,hflt,hgPrice,HS,A.τpos]
  let L := X.image leaf
  have hLI : Set.InjOn leaf (X : Set E) := by
    intro e he j hj H
    apply hInj
    rw [hForm e he,hForm j hj,H]
  have hL6 : 6≤L.card := by simpa only [L,Finset.card_image_of_injOn hLI] using h6
  have cover (e : E) (he : e∈X) :
      ∃ g∈b,blockers ed (priceHigh h τ t) e={g} ∧ leaf e∈ed g :=
    C.retained_leaf_cover A T c f e center (leaf e) hf ht (hForm e he)
      (hKeep e he).1 (hKeep e he).2 (hT e he).1 (hT e he).2 hMiss (hPost e he)
  have hL : L⊆b.biUnion ed := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨g,hgb,_,hg⟩ := cover e he
    exact Finset.mem_biUnion.mpr ⟨g,hgb,hg⟩
  let full := fullyCoveredSide ed b L
  have Hfull : 2≤full.card := two_of_three_fully_covered ed b L
    (matching_subset (C.right.trans (Finset.filter_subset _ _)) ht) hb3 hRank hL hL6
  have Hno := gain_no_two_fully_used_coverers b full (blockers ed (priceHigh h τ s)) f g h h τ σ
    A.τpos A.σsmall hb3 (Finset.filter_subset _ _) hgb hfg hdegG ?_ ?_ hDegree ?_ hleaf hflt ?_
  · omega
  · intro u hub huf
    have HU : u∈blockers ed (priceHigh h τ t) f :=
      Finset.mem_filter.mpr ⟨C.right hub,fun HD=>(Finset.mem_filter.mp huf).2 HD.symm⟩
    rwa [hgU,Finset.mem_singleton] at HU
  · intro u hub
    exact ⟨A.pivot u,(A.pivot_spec u (hBU u hub)).1⟩
  · intro j hj r hr hrf
    obtain ⟨hjb,hfull⟩ := Finset.mem_filter.mp hj
    obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hr).2
    obtain ⟨hvj,hvr⟩ := Finset.mem_inter.mp hv
    obtain ⟨e,he,hev⟩ := Finset.mem_image.mp (hfull hvj)
    obtain ⟨j',hj'b,hj'B,hj'V⟩ := cover e he
    have HH : j=j' := by
      by_contra H
      exact Finset.disjoint_left.mp (ht j (Finset.mem_filter.mp (C.right hjb)).1
        j' (Finset.mem_filter.mp (C.right hj'b)).1 H) hvj (hev ▸ hj'V)
    have hfPrice : τ≤h f := (Finset.mem_filter.mp (C.left hf)).2
    have HK := A.gain_kept_pivot_weak c e f (hKeep e he).1 (hKeep e he).2
    have hfB := (A.pivot_spec e HK.1).1
    rw [(hKeep e he).2] at hfB
    have hre : r∈blockers ed (priceHigh h τ s) e :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,fun HD=>
        Finset.disjoint_left.mp HD (by simp [hForm e he,hev]) hvr⟩
    have HT := T.insertion_test {e} (Finset.singleton_subset_iff.mpr (hT e he).1) (by simp) (hSingM e)
    rw [← HH] at hj'B
    exact robust_cover_price_separates ed h τ σ ℓ s t e f j r A.τpos A.σsmall A.ℓsmall
      A.inhabitedEdges A.price_nonneg hfPrice hfB hre hrf hj'B HK.2 (hT e he).2 HT
  · intro r hr
    have HR := (A.pivot_spec g (hBU g hgb)).2 r hr
    have HX := hBR g hgb
    unfold TolerantSamplingDraw.offset loss at HX
    linarith only [HX,HR,mul_nonneg A.ℓnonneg A.τpos.le]

#print axioms GainCleanComponent.mixed_six_leaf_exclusion
end
end FKS
