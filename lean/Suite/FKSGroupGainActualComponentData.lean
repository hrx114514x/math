import Suite.FKSGroupGainCleanCover
import Suite.FKSGroupGainDirtyGraph
import Suite.FKSSamplingDirtyComponents

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1750000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_actual_component_tagged_sum {M : Type} [AddCommMonoid M]
    (ed : E → Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t) (F G : E → M) :
    (∑ e∈actualComponentVertices ed s t C,e.elim (fun e=>F e.1) (fun e=>G e.1))=
      (∑ e∈leftMatchingComponent ed s t C,F e)+(∑ e∈rightMatchingComponent ed s t C,G e) := by
  classical
  rw [actualComponentVertices,Finset.sum_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  unfold leftMatchingComponent rightMatchingComponent
  rw [Finset.sum_image (fun _ _ _ _ H=>Subtype.ext H),Finset.sum_image (fun _ _ _ _ H=>Subtype.ext H),
    Finset.sum_filter,Finset.sum_filter]
  simp only [Finset.attach_eq_univ]

theorem gain_actual_component_size
    (ed : E → Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t) :
    (actualComponentVertices ed s t C).card=
      (leftMatchingComponent ed s t C).card+(rightMatchingComponent ed s t C).card := by
  have H := gain_actual_component_tagged_sum (M:=ℕ) ed s t C (fun _=>1) (fun _=>1)
  have HC (e : ↥s⊕↥t) : e.elim (fun _=>(1:ℕ)) (fun _=>(1:ℕ))=1 := by cases e <;> rfl
  simp only [HC,Finset.sum_const,nsmul_eq_mul,mul_one] at H
  exact H

theorem gain_actual_component_no_isolates_of_usable (ed : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent ed s t)
    (hL : ∀ e∈leftMatchingComponent ed s t C,(blockers ed t e).Nonempty)
    (hR : ∀ e∈rightMatchingComponent ed s t C,(blockers ed s e).Nonempty) :
    (leftMatchingComponent ed s t C).biUnion (blockers ed t)=rightMatchingComponent ed s t C ∧
    (rightMatchingComponent ed s t C).biUnion (blockers ed s)=leftMatchingComponent ed s t C := by
  obtain ⟨ha,hb,hab,hba⟩ := matchingComponent_closures ed s t C
  constructor
  · refine Finset.Subset.antisymm hab ?_
    intro f hf
    obtain ⟨e,he⟩ := hR f hf
    have hea := hba (Finset.mem_biUnion.mpr ⟨f,hf,he⟩)
    exact Finset.mem_biUnion.mpr ⟨e,hea,Finset.mem_filter.mpr
      ⟨hb hf,fun Hd => (Finset.mem_filter.mp he).2 Hd.symm⟩⟩
  · refine Finset.Subset.antisymm hba ?_
    intro e he
    obtain ⟨f,hf⟩ := hL e he
    have hfb := hab (Finset.mem_biUnion.mpr ⟨e,he,hf⟩)
    exact Finset.mem_biUnion.mpr ⟨f,hfb,Finset.mem_filter.mpr
      ⟨ha he,fun Hd => (Finset.mem_filter.mp hf).2 Hd.symm⟩⟩

theorem gain_insertion_move_matching (ed : E → Finset V) (s U : Finset E)
    (hs : Matching ed s) (hU : Matching ed U) : Matching ed (insertionMove ed s U) := by
  intro e he f hf hne
  rcases Finset.mem_union.mp he with hE|hE <;> rcases Finset.mem_union.mp hf with hF|hF
  · exact hs e (Finset.mem_sdiff.mp hE).1 f (Finset.mem_sdiff.mp hF).1 hne
  · by_contra H
    exact (Finset.mem_sdiff.mp hE).2 (Finset.mem_biUnion.mpr
      ⟨f,hF,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hE).1,fun HD=>H HD.symm⟩⟩)
  · by_contra H
    exact (Finset.mem_sdiff.mp hF).2 (Finset.mem_biUnion.mpr
      ⟨e,hE,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hF).1,H⟩⟩)
  · exact hU e hE f hF hne

/-- Actual clean component from the original finite near-optimal pair,
without assumed price tests or separately selected graph sides. -/
theorem gain_actual_clean_component_data (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (s t : Finset E) (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (hs : Matching ed s) (ht : Matching ed t)
    (hS : ∀ U,Matching ed U → (∑ e∈U,h e) ≤ (∑ e∈s,h e)+σ*τ)
    (hT : ∀ U,Matching ed U → (∑ e∈U,h e) ≤ (∑ e∈t,h e)+σ*τ)
    (hClean : pollingComponentInterference ed h τ s t C ≤ σ*τ) :
    let a := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    let b := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    GainCleanComponent ed h τ σ s t a b ∧
      (∀ e,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u) ≤ (∑ u∈s,h u)+σ*τ) ∧
      (∀ e,(∑ u∈insertionMove ed (samplingFlip ed h τ t b a) {e},h u) ≤ (∑ u∈t,h u)+σ*τ) := by
  dsimp only
  let a := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
  let b := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
  obtain ⟨HA,HB,HAB,HBA⟩ := matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ t) C
  have HaM : Matching ed a := matching_subset (HA.trans (Finset.filter_subset _ _)) hs
  have HbM : Matching ed b := matching_subset (HB.trans (Finset.filter_subset _ _)) ht
  have HS := samplingFlip_is_matching ed h τ s a b hs HbM HBA
  have HT := samplingFlip_is_matching ed h τ t b a ht HaM HAB
  have WC := gain_actual_component_tagged_sum ed (priceHigh h τ s) (priceHigh h τ t) C
    (lowInterference ed h τ t) (lowInterference ed h τ s)
  change pollingComponentInterference ed h τ s t C=(∑ e∈a,lowInterference ed h τ t e)+
    (∑ e∈b,lowInterference ed h τ s e) at WC
  rw [WC,add_comm] at hClean
  refine ⟨⟨HA,HB,HBA,HAB,hClean,hS _ HS,hT _ HT⟩,fun e=>hS _ (gain_insertion_move_matching ed _ _ HS ?_),
    fun e=>hT _ (gain_insertion_move_matching ed _ _ HT ?_)⟩ <;>
      intro p hp q hq hne <;>
      exact (hne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim

#print axioms gain_actual_clean_component_data
end
end FKS
