import Suite.FKSSamplingActualStarOpen

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem clean_actual_single_price_balance (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ u))
    (hs : 0<P s) (hu : 0<P u) (hClean : C∉actualDirtyComponents ed h τ σ Bad s u)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) (hh : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty) (f g : E)
    (hL : leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u) C={f})
    (hR : rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u) C={g}) :
    h g-h f≤2*σ*τ ∧ h f-h g≤2*σ*τ := by
  obtain ⟨hLs,hRs,hB₁,hB₂⟩ := matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ u) C
  obtain ⟨hT₁,hT₂,hT₃,_⟩ := clean_actual_component_conditions ed h τ σ P Bad s u C hs hu hClean hTest
  have H := clean_flip_price_balance ed h τ σ s u _ _ hne hh hLs hRs hB₂ hB₁ hT₁ hT₂ hT₃
  simpa only [hL,hR,Finset.sum_singleton] using H

/-- A clean single exchange at e₂ cannot turn into another clean single
exchange at its rejected, high-priced old neighbor e₁. -/
theorem opened_path_single_cannot_be_clean_single_again (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t u : Finset E)
    (e₁ e₂ g : E) (hf₁ : e₁∈priceHigh h τ s) (hf₂ : e₂∈priceHigh h τ t)
    (hPrice : 2*h e₁<h e₂) (hτ : 0<τ) (hσ : σ<1/4)
    (hS : 0<P s) (hT : 0<P t) (hU : 0<P u)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) (hh : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty) (hMeet : (ed e₁∩ed g).Nonempty)
    (hC : samplingPivotComponent ed h τ t u e₂ hf₂∉actualDirtyComponents ed h τ σ Bad t u)
    (hL : leftMatchingComponent ed (priceHigh h τ t) (priceHigh h τ u)
      (samplingPivotComponent ed h τ t u e₂ hf₂)={e₂})
    (hR : samplingPivotOpposite ed h τ t u e₂ hf₂={g}) :
    g∈samplingPivotOpposite ed h τ s u e₁ hf₁ ∧
    (samplingPivotComponent ed h τ s u e₁ hf₁∈actualDirtyComponents ed h τ σ Bad s u ∨
      ¬(leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u)
        (samplingPivotComponent ed h τ s u e₁ hf₁)={e₁} ∧
        samplingPivotOpposite ed h τ s u e₁ hf₁={g})) := by
  classical
  have hRight : g∈samplingPivotOpposite ed h τ t u e₂ hf₂ := by
    rw [hR]
    exact Finset.mem_singleton_self g
  have hG : g∈priceHigh h τ u :=
    (matchingComponent_closures ed (priceHigh h τ t) (priceHigh h τ u)
      (samplingPivotComponent ed h τ t u e₂ hf₂)).2.1 hRight
  have hJ : matchingLinkAdj ed (priceHigh h τ s) (priceHigh h τ u)
    (Sum.inl ⟨e₁,hf₁⟩) (Sum.inr ⟨g,hG⟩) := hMeet
  have hGE : g∈samplingPivotOpposite ed h τ s u e₁ hf₁ :=
    (mem_rightMatchingComponent _ _ _ _ _).mpr ⟨hG,(Quot.sound hJ).symm⟩
  refine ⟨hGE,?_⟩
  by_cases HD : samplingPivotComponent ed h τ s u e₁ hf₁∈actualDirtyComponents ed h τ σ Bad s u
  · exact Or.inl HD
  · refine Or.inr (fun hb=>?_ )
    have H := (clean_actual_single_price_balance ed h τ σ P Bad t u _ hT hU hC hTest hh hne _ _ hL hR).2
    have Hb := (clean_actual_single_price_balance ed h τ σ P Bad s u _ hS hU HD hTest hh hne _ _ hb.1 hb.2).1
    have hf₁' := (Finset.mem_filter.mp hf₁).2
    have hST := mul_lt_mul_of_pos_right hσ hτ
    linarith only [H,Hb,hf₁',hST,hPrice]

/-- The attempted six-path return is impossible when the closing edge
is rejected at e₆ and also blocks the higher-priced old first edge. -/
theorem opened_path_return_forces_dirty (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s u : Finset E)
    (e₁ g : E) (hf₁ : e₁∈priceHigh h τ s) (hG : g∈priceHigh h τ u)
    (hOnly : blockers ed (priceHigh h τ u) e₁={g}) (hPrice : h g<h e₁/2)
    (hτ : 0<τ) (hσ : σ<1/4)
    (hU : 0<P u) (hTest : SamplingTests ed h P Bad τ (σ*τ)) (hh : ∀ e,0≤h e)
    (hne : ∀ e,(ed e).Nonempty) :
    samplingPivotComponent ed h τ s u e₁ hf₁∈actualDirtyComponents ed h τ σ Bad s u := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  let C := samplingPivotComponent ed h τ s u e₁ hf₁
  have hC := every_actual_component_is_listed ed a b C
  by_contra HD
  have H : ¬(Bad s∨Bad u∨σ*τ<pollingComponentInterference ed h τ s u C) :=
    fun H=>HD (Finset.mem_filter.mpr ⟨hC,H⟩)
  push_neg at H
  rw [sampling_component_interference_sides] at H
  have hL : e₁∈leftMatchingComponent ed a b C :=
    sampling_pivot_in_own_component ed h τ s u e₁ hf₁
  have hLow : lowInterference ed h τ u e₁≤σ*τ := by
    have HL := Finset.single_le_sum
      (f:=lowInterference ed h τ u) (fun e _=>Finset.sum_nonneg (fun j _=>hh j)) hL
    have HR : 0≤∑ e∈rightMatchingComponent ed a b C,lowInterference ed h τ s e :=
      Finset.sum_nonneg (fun e _=>Finset.sum_nonneg (fun j _=>hh j))
    linarith only [HL,HR,H.2.2]
  have he₁ := (Finset.mem_filter.mp hf₁).2
  have hIns := hTest.insert u hU H.2.1 {e₁} (by simp) (singleton_sampling_matching ed e₁)
    (by simpa only [Finset.mem_singleton,forall_eq] using he₁)
  have HI := single_insert_price_eq ed h u e₁ (hne e₁)
  have HC := weight_blockers_high_low ed h τ u e₁
  unfold loss at HC
  rw [hOnly,Finset.sum_singleton] at HC
  unfold samplingPrice at hIns
  have Hσ := mul_lt_mul_of_pos_right hσ hτ
  linarith only [HI,HC,hIns,hLow,he₁,Hσ,hPrice]

#print axioms opened_path_single_cannot_be_clean_single_again
#print axioms opened_path_return_forces_dirty
end
end FKS
