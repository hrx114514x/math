import Suite.FKSSamplingB4Offer
import Suite.FKSSamplingBridgeMark

namespace FKS
open scoped BigOperators
open SimpleGraph
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_two_vertex_sides (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (f g : E)
    (hf : f∈leftMatchingComponent ed a b C) (hg : g∈rightMatchingComponent ed a b C)
    (hSmall : (actualComponentVertices ed a b C).card<3) :
    leftMatchingComponent ed a b C={f} ∧ rightMatchingComponent ed a b C={g} := by
  have HL : 0<(leftMatchingComponent ed a b C).card := Finset.card_pos.mpr ⟨f,hf⟩
  have HR : 0<(rightMatchingComponent ed a b C).card := Finset.card_pos.mpr ⟨g,hg⟩
  rw [sampling_component_card_side_sum] at hSmall
  have hL : (leftMatchingComponent ed a b C).card=1 := by omega
  have hR : (rightMatchingComponent ed a b C).card=1 := by omega
  exact ⟨(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hf)
      (by rw [hL,Finset.card_singleton])).symm,
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hg)
      (by rw [hR,Finset.card_singleton])).symm⟩

def SamplingB6BridgeMarkClass (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad : Finset E→Prop) (s u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u)) : Prop :=
  C∈actualDirtyComponents ed h τ σ Bad s u ∨
    (3≤(actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ u) C).card ∧
      ∃ j : ↥(priceHigh h τ s) ⊕ ↥(priceHigh h τ u),
        linkComponentMk ed (priceHigh h τ s) (priceHigh h τ u) j=C ∧ 3≤(ed (samplingTagLabel j)).card)

/-- All possible outcomes on the genuine v₁-missing event in the
bridge orientation yield a qualifying mark at one of the two old
pivots. The component used may depend on the actual third sample. -/
theorem actual_B6_bridge_has_mark (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t u : Finset E)
    (e₁ e₂ : E) (v₀ v₁ : V) (he : ed e₁={v₀,v₁}) (hv₁ : v₁∈ed e₂) (hRank₂ : (ed e₂).card=2)
    (hf₁ : e₁∈priceHigh h τ s) (hf₂ : e₂∈priceHigh h τ t) (hNe : e₁≠e₂)
    (hOnly : blockers ed (priceHigh h τ t) e₁={e₂}) (hLow : lowInterference ed h τ t e₁≤σ*τ)
    (hPrice : 2*h e₁<h e₂) (hBridge : (groundTwoGraph ed).IsBridge s(v₁,v₀))
    (hMiss : pointUncoveredHigh ed h τ v₁ u)
    (hRank : ∀ e,2≤(ed e).card) (hInj : Function.Injective ed)
    (hP : Law ed P) (hS : 0<P s) (hT : 0<P t) (hU : 0<P u)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hτ : 0<τ) (hσ : σ<1/5) (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    SamplingB6BridgeMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u e₂ hf₂) ∨
    SamplingB6BridgeMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u e₁ hf₁) := by
  classical
  let a := priceHigh h τ t
  let b := priceHigh h τ u
  let a₁ := priceHigh h τ s
  let C := samplingPivotComponent ed h τ t u e₂ hf₂
  let C₁ := samplingPivotComponent ed h τ s u e₁ hf₁
  by_cases HD : C∈actualDirtyComponents ed h τ σ Bad t u
  · exact Or.inl (Or.inl HD)
  have hHigh₁ := (Finset.mem_filter.mp hf₁).2
  obtain ⟨q,hq,hqR⟩ := actual_opening_bridge_forces_higher_rank ed h τ σ P Bad t u
    e₁ e₂ v₀ v₁ he hv₁ hf₂ hHigh₁ hNe hOnly hLow hBridge hMiss hRank hInj hP hT hU hh hne hτ hσ hTest HD
  by_cases Hbig : 3≤(actualComponentVertices ed a b C).card
  · exact Or.inl (Or.inr ⟨Hbig,q,hq,hqR⟩)
  have hF : e₂∈leftMatchingComponent ed a b C := sampling_pivot_in_own_component ed h τ t u e₂ hf₂
  obtain ⟨g,hg,hMeet⟩ := actual_clean_flip_forces_unique_high_client ed h τ σ P Bad t u C e₁ e₂
    hh hne hτ hσ hT hU HD hTest hHigh₁ hF hOnly hLow
  obtain ⟨hL,hR⟩ := sampling_two_vertex_sides ed a b C e₂ g hF hg (lt_of_not_ge Hbig)
  have hGR : 3≤(ed g).card := by
    cases q with
    | inl j =>
      have Hq : j.val∈leftMatchingComponent ed a b C :=
        (mem_leftMatchingComponent ed a b C j.val).mpr ⟨j.property,hq⟩
      rw [hL,Finset.mem_singleton] at Hq
      change 3≤(ed j.val).card at hqR
      rw [Hq,hRank₂] at hqR
      omega
    | inr j =>
      have Hq : j.val∈rightMatchingComponent ed a b C :=
        (mem_rightMatchingComponent ed a b C j.val).mpr ⟨j.property,hq⟩
      rw [hR,Finset.mem_singleton] at Hq
      change 3≤(ed j.val).card at hqR
      rwa [Hq] at hqR
  have hOpen := opened_path_single_cannot_be_clean_single_again ed h τ σ P Bad s t u e₁ e₂ g
    hf₁ hf₂ hPrice hτ (hσ.trans (by norm_num)) hS hT hU hTest hh hne
    (Finset.not_disjoint_iff_nonempty_inter.mp (fun H=>hMeet H.symm)) HD hL hR
  refine Or.inr ?_
  rcases hOpen.2 with Hdirty|Hnot
  · exact Or.inl Hdirty
  · have hBig : 3≤(actualComponentVertices ed a₁ b C₁).card := by
      by_contra! H
      exact Hnot (sampling_two_vertex_sides ed a₁ b C₁ e₁ g
        (sampling_pivot_in_own_component ed h τ s u e₁ hf₁) hOpen.1 H)
    obtain ⟨hGB,hGC⟩ := (mem_rightMatchingComponent ed a₁ b C₁ g).mp hOpen.1
    exact Or.inr ⟨hBig,Sum.inr ⟨g,hGB⟩,hGC,hGR⟩

#print axioms sampling_two_vertex_sides
#print axioms actual_B6_bridge_has_mark
end
end FKS
