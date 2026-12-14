import Suite.FKSGroupGainCleanCover
import Suite.FKSGroupGainTwoSideCost
import Suite.FKSGroupGraphTwo

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1650000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- Tree count and true side closure force exactly one common neighbor.
The real high-price flip inequality then controls the tied costs. -/
theorem GainCleanComponent.two_side_ordinary
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (ha2 : a.card=2) (hTree : (componentLinks ed a b).card=b.card+1)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hU : ∀ e∈a,T.usable e)
    (hWindow : ∀ e∈a,T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (hRank : ∀ e∈a,2≤(ed e).card) :
    (∑ e∈a,T.gainMeanOrdinary e)≤13/14 := by
  classical
  obtain ⟨e,f,hef,hA⟩ := Finset.card_eq_two.mp ha2
  have he : e∈a := by simp [hA]
  have hf : f∈a := by simp [hA]
  let K := blockers ed (priceHigh h τ t) e
  let L := blockers ed (priceHigh h τ t) f
  have hB : K∪L=b := by
    rw [hA,Finset.biUnion_insert,Finset.singleton_biUnion] at hReverseUnion
    exact hReverseUnion
  have hBe : K⊆b := fun g hg => hB ▸ Finset.mem_union_left L hg
  have hBf : L⊆b := fun g hg => hB ▸ Finset.mem_union_right K hg
  have HB {u : E} (HU : blockers ed (priceHigh h τ t) u⊆b) :
      blockers ed b u=blockers ed (priceHigh h τ t) u := by
    ext v
    simp only [blockers,Finset.mem_filter]
    exact ⟨fun H=>⟨C.right H.1,H.2⟩,fun H=>⟨HU (Finset.mem_filter.mpr H),H.2⟩⟩
  have HN := componentLinks_card_left_degrees ed a b
  rw [hTree,hA,Finset.sum_insert (by simpa using hef),Finset.sum_singleton,HB hBe,HB hBf] at HN
  change b.card+1=K.card+L.card at HN
  have HI := Finset.card_union_add_card_inter K L
  rw [hB] at HI
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show (K∩L).card=1 by omega)
  have HW := (clean_flip_price_balance ed h τ σ s t a b A.inhabitedEdges A.price_nonneg
    C.left C.right C.forwardClosed C.backwardClosed C.clean C.forwardTest C.backwardTest).1
  rw [hA,Finset.sum_insert (by simpa using hef),Finset.sum_singleton] at HW
  have H := T.gain_clean_two_side_ordinary_bound b e f g hB hg HW (hU e he) (hU f hf)
    (hWindow e he) (hWindow f hf) (hRank e he) (hRank f hf)
  rw [hA,Finset.sum_insert (by simpa using hef),Finset.sum_singleton]
  exact H

#print axioms GainCleanComponent.two_side_ordinary
end
end FKS
