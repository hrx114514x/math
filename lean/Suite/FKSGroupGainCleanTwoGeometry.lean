import Suite.FKSGroupGainCleanTwoActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanComponent.two_side_both_tied_actual
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (ha2 : a.card=2) (hTree : (componentLinks ed a b).card=b.card+1)
    (hReverseUnion : a.biUnion (blockers ed (priceHigh h τ t))=b)
    (hU : ∀ e∈a,T.usable e)
    (hWindow : ∀ e∈a,T.offset e∉Set.Ioc (ℓ*τ) ((ℓ+20*σ)*τ))
    (hStrict : ∀ e∈a,¬T.isStrict e) :
    ∀ e∈a,T.isTied e := by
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
  have H := T.gain_clean_two_side_both_tied b e f g hB hg HW (hU e he) (hU f hf)
    (hWindow e he) (hWindow f hf) (hStrict e he) (hStrict f hf)
  intro q hq
  rw [hA] at hq
  rcases (by simpa using hq : q=e∨q=f) with rfl|rfl
  · exact H.1
  · exact H.2

#print axioms GainCleanComponent.two_side_both_tied_actual
end
end FKS
