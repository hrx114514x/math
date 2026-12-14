import Suite.FKSGroupGainCleanLargeActual
import Suite.FKSGroupGainRejectedStar

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanCostRow.rejected_star_zero
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainCleanCostRow C A T c)
    (ht : Matching ed t) (f : E) (ha : a={f})
    (hUse : ∀ g∈b,A.usable g)
    (hReject : ∀ g∈b,(ℓ+20*σ)*τ<A.offset g) :
    K.residual C A T c=0 := by
  classical
  unfold GainCleanCostRow.residual
  apply Finset.sum_eq_zero
  intro j hj
  let H := priceHigh h τ Finset.univ
  let t' := gainHighProject H t
  let B := K.B
  let L := B.gainLiveLow K.keep K.cover j
  have hnonneg := B.gainLiveResidual_nonneg K.keep t' K.cover j
  by_contra H0
  have Hpos := lt_of_le_of_ne hnonneg (Ne.symm H0)
  have HL' := B.gainLiveLow_rate K.keep t' K.cover j Hpos
  have HL : L.Nonempty := Finset.card_pos.mp (by have H := HL'.2.1; change 4 ≤ L.card at H; omega)
  obtain ⟨e,he⟩ := HL
  obtain ⟨_,hLeaf,hLab,hKeep,hRank⟩ := Finset.mem_filter.mp he
  obtain ⟨F,hFa,hJ⟩ := K.pivots j hj
  have hF : F.1=f := Finset.mem_singleton.mp (ha ▸ hFa)
  have hFh : f∈priceHigh h τ s := hF ▸ C.left hFa
  have hE : A.gainHighLabel c e=Sum.inl F := hLab.trans hJ
  have Hkept := (A.gain_high_label_inl_iff c e F).mp hE
  have Hweak := A.gain_kept_pivot_weak c e.1 f Hkept.1 (Hkept.2.trans hF)
  have HPost := K.post_test j hj e hLeaf hLab hKeep
  have hMc (g : E) (hg : g∈priceHigh h τ t) : B.center j.1∉ed g := by
    have hG : g∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hg).2⟩
    let G : GainHighLabelType h τ := ⟨g,hG⟩
    exact (HL'.1 G ((gainHighProject_mem H t G).mpr (Finset.mem_filter.mp hg).1)).2
  have hDeep (g : E) (hg : g∈b) : h g<h f/2-(ℓ+20*σ)*τ := by
    have HP := (A.pivot_spec g (hUse g hg)).1
    have HCl : blockers ed (priceHigh h τ s) g⊆{f} := fun p hp=>ha ▸
      C.forwardClosed (Finset.mem_biUnion.mpr ⟨g,hg,hp⟩)
    have HPiv : A.pivot g=f := Finset.mem_singleton.mp (HCl HP)
    have HBlock : blockers ed (priceHigh h τ s) g={f} :=
      le_antisymm HCl (Finset.singleton_subset_iff.mpr (HPiv ▸ HP))
    have HG := hReject g hg
    rw [TolerantSamplingDraw.offset,loss,HBlock,Finset.sum_singleton,HPiv] at HG
    linarith only [HG]
  have Hleaf := (B.leaf_form e hLeaf).2
  rw [hLab] at Hleaf
  refine gain_rejected_star_excludes_retained_client ed h τ σ ℓ s t b e.1 f (B.center j.1)
    (B.leaf e) A T Hleaf.symm ht hFh C.right ?_ ?_ ?_ ?_ ?_ ?_
    ⟨Hweak.1,Hkept.2.trans hF,by simpa only [TolerantSamplingDraw.offset,Hkept.2,hF] using Hweak.2⟩
    (K.retained e hKeep).1 (K.retained e hKeep).2 hMc hDeep
  · exact ha ▸ C.forwardClosed
  · rw [← ha]
    exact C.backwardClosed
  · have H := C.clean
    rw [ha,Finset.sum_singleton] at H
    exact H
  · rw [← ha]
    exact C.forwardTest
  · rw [← ha]
    exact C.backwardTest
  · rw [← ha]
    exact HPost

#print axioms GainCleanCostRow.rejected_star_zero
end
end FKS
