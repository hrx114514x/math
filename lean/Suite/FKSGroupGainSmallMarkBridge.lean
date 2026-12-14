import Suite.FKSGroupGainSmallClassification
import Suite.FKSGroupGainActualComponentData
import Suite.FKSSamplingActualMarkStats

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_usable_positive_rejection {ed : E → Finset V} {h : E → ℝ} {s : Finset E} {τ σ ℓ : ℝ}
    (D : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : D.usable e)
    (H : ℓ*τ < D.offset e) : SamplingPositiveRejection ed h (priceHigh h τ s) e := by
  obtain ⟨hM,hMax⟩ := D.pivot_spec e he
  refine ⟨D.pivot e,hM,hMax,?_⟩
  have h0 := mul_nonneg D.ℓnonneg D.τpos.le
  unfold TolerantSamplingDraw.offset at H
  linarith only [h0,H]

theorem gain_small_mark_shape (ed : E → Finset V) (h : E → ℝ) (τ σ ℓ : ℝ)
    (s t : Finset E) (C : highComponentType ed h τ s t)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ) :
    let a := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    let b := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    ∀ (D : GainCleanComponent ed h τ σ s t a b),
    a.card+b.card=(componentLinks ed a b).card+1 →
    (∀ e∈a,T.usable e) → (∀ e∈b,A.usable e) →
    (D.smallB4 A T ∨ D.smallB6 A T) →
    (SamplingB4StructuralShape ed (priceHigh h τ s) (priceHigh h τ t) C ∨
      SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C) := by
  intro a b D hTree hAU hBU H
  obtain ⟨hR,hF⟩ := gain_actual_component_no_isolates_of_usable ed (priceHigh h τ s) (priceHigh h τ t) C
    (fun e he=>let H:=T.pivot_exists e (hAU e he); ⟨H.choose,H.choose_spec.1⟩)
    (fun e he=>let H:=A.pivot_exists e (hBU e he); ⟨H.choose,H.choose_spec.1⟩)
  change a.biUnion (blockers ed (priceHigh h τ t))=b at hR
  change b.biUnion (blockers ed (priceHigh h τ s))=a at hF
  rcases H with (⟨f,hf,hb,hRank,hLeaf⟩|⟨f,hf,ha,hRank,hLeaf⟩)|⟨ha,hb,hRankA,hRankB,hrejA,hrejB⟩
  · refine Or.inl (Or.inl ⟨f,hf,hRank,hb,fun e he=>⟨(hLeaf e he).1,?_⟩⟩)
    rw [hf,Finset.singleton_biUnion] at hR
    change e∈b at he
    rw [← hR] at he
    exact Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp he).2
  · refine Or.inl (Or.inr ⟨f,hf,hRank,ha,fun e he=>⟨(hLeaf e he).1,?_⟩⟩)
    rw [hf,Finset.singleton_biUnion] at hF
    change e∈a at he
    rw [← hF] at he
    exact Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp he).2
  · have hLinks := actualComponentLinks_card ed (priceHigh h τ s) (priceHigh h τ t) C
    change _=(componentLinks ed a b).card at hLinks
    refine Or.inr ⟨ha,hb,by omega,?_,fun e he=>gain_usable_positive_rejection A e (hBU e he) (hrejB e he),
      fun e he=>gain_usable_positive_rejection T e (hAU e he) (hrejA e he)⟩
    intro j hj
    rcases j with e|e
    · apply hRankA e.1
      unfold a leftMatchingComponent
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨by simp,hj⟩,rfl⟩
    · apply hRankB e.1
      unfold b rightMatchingComponent
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨by simp,hj⟩,rfl⟩

#print axioms gain_small_mark_shape
end
end FKS
