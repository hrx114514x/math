import Suite.FKSGroupGainRejectedStar
import Suite.FKSGroupGainProjectedPartition
import Suite.FKSGroupSixUsed

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- The tested maps and inequalities for one literal clean component.
The flip and post-flip eligibility premises are stated separately from
the budget being proved. -/
structure GainCleanComponent (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s t a b : Finset E) : Prop where
  left : a⊆priceHigh h τ s
  right : b⊆priceHigh h τ t
  forwardClosed : b.biUnion (blockers ed (priceHigh h τ s))⊆a
  backwardClosed : a.biUnion (blockers ed (priceHigh h τ t))⊆b
  clean : (∑ u∈b,lowInterference ed h τ s u)+(∑ v∈a,lowInterference ed h τ t v)≤σ*τ
  forwardTest : (∑ u∈samplingFlip ed h τ s a b,h u)≤(∑ u∈s,h u)+σ*τ
  backwardTest : (∑ u∈samplingFlip ed h τ t b a,h u)≤(∑ u∈t,h u)+σ*τ

theorem GainCleanComponent.symm (C : GainCleanComponent ed h τ σ s t a b) :
    GainCleanComponent ed h τ σ t s b a :=
  ⟨C.right,C.left,C.backwardClosed,C.forwardClosed,by rw [add_comm]; exact C.clean,
    C.backwardTest,C.forwardTest⟩

theorem TolerantSamplingDraw.gain_kept_pivot_weak
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V) (e f : E)
    (he : A.kept c e) (hf : A.pivot e=f) :
    A.usable e ∧ loss ed (priceHigh h τ s) h e-h f/2≤ℓ*τ := by
  have H : A.usable e ∧ A.offset e≤ℓ*τ := by
    rcases he with he|he
    · exact ⟨he.1,A.strict_weak e he⟩
    · exact ⟨he.1.1,he.1.2.2⟩
  rw [TolerantSamplingDraw.offset,hf] at H
  exact H

/-- The true incoming matching's unique blocker of a live retained
two-edge is in the same graph component as its old pivot. -/
theorem GainCleanComponent.retained_leaf_cover
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (f e : E) (v w : V) (hf : f∈a)
    (ht : Matching ed t) (hE : ed e={v,w})
    (he : A.kept c e) (hP : A.pivot e=f) (hET : e∈T.active)
    (hLow : lowInterference ed h τ t e≤σ*τ)
    (hMiss : ∀ g∈priceHigh h τ t,v∉ed g)
    (hPost : (∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u)≤(∑ u∈s,h u)+σ*τ) :
    ∃ g∈b,blockers ed (priceHigh h τ t) e={g} ∧ w∈ed g := by
  classical
  have HW := A.gain_kept_pivot_weak c e f he hP
  have HP := (A.pivot_spec e HW.1).1
  rw [hP] at HP
  obtain ⟨g,hgb,hge⟩ := clean_flip_retained_client_covered ed h τ σ ℓ s t a b e f
    A.inhabitedEdges A.price_nonneg A.τpos A.σsmall A.ℓsmall C.left C.right
    C.forwardClosed C.backwardClosed C.clean C.forwardTest C.backwardTest hPost hf HP HW.1.2 HW.2
  have hM : Matching ed ({e}:Finset E) := by
    intro p hp q hq hne
    exact (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
  have HT := T.insertion_test {e} (Finset.singleton_subset_iff.mpr hET) (by simp) hM
  obtain ⟨g',hg'H,hg'U,hgw⟩ := missing_center_single_cover ed h τ σ t e v w hE T.τpos
    (T.σsmall.trans_lt (by norm_num)) (T.price_high e hET) T.inhabitedEdges ht hMiss hLow HT
  have hgB : g∈blockers ed (priceHigh h τ t) e :=
    Finset.mem_filter.mpr ⟨C.right hgb,fun HD=>hge HD.symm⟩
  have HG : g=g' := Finset.mem_singleton.mp (hg'U ▸ hgB)
  exact ⟨g,hgb,HG.symm ▸ hg'U,HG.symm ▸ hgw⟩

/-- Six or more actual retained two-edges of a common center force
that center into any pivot of rank at most five: the distinct leaves
are an injection by literal edge injectivity, not by a weighted law. -/
theorem TolerantSamplingDraw.gain_retained_center_on_small_pivot
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (f : E) (X : Finset E) (center : V) (leaf : E→V)
    (hi : Function.Injective ed) (hR : (ed f).card<X.card)
    (hE : ∀ e∈X,ed e={center,leaf e})
    (hKeep : ∀ e∈X,A.kept c e ∧ A.pivot e=f) : center∈ed f := by
  classical
  by_contra H
  have HI : Set.InjOn leaf (X : Set E) := by
    intro e he g hg H
    apply hi
    rw [hE e he,hE g hg,H]
  have Hsub : X.image leaf⊆ed f := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    have HW := A.gain_kept_pivot_weak c e f (hKeep e he).1 (hKeep e he).2
    have HP := (A.pivot_spec e HW.1).1
    rw [(hKeep e he).2] at HP
    have HP' := Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp HP).2
    obtain ⟨q,hq⟩ := HP'
    obtain ⟨hqe,hqf⟩ := Finset.mem_inter.mp hq
    rw [hE e he] at hqe
    rcases (by simpa using hqe : q=center∨q=leaf e) with rfl|rfl
    · exact (H hqf).elim
    · exact hqf
  have HC := Finset.card_le_card Hsub
  rw [Finset.card_image_of_injOn HI] at HC
  exact (not_le_of_gt hR) HC

#print axioms GainCleanComponent.retained_leaf_cover
#print axioms TolerantSamplingDraw.gain_retained_center_on_small_pivot
end
end FKS
