import Suite.FKSSamplingClosingEdgeGeometry
import Suite.FKSSamplingOpeningPathMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- An attempted clean all-rejected six-path return, whose genuine old
arc survives, forces the other inspected component to be dirty. -/
theorem actual_B6_cyclic_return_dirties_other (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t u : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ t) (priceHigh h τ u))
    (v : Fin 7→V) (hv : Function.Injective v) (e₁ e₂ e₃ e₄ e₅ e₆ g : E)
    (h₁ : ed e₁={v 0,v 1}) (h₂ : ed e₂={v 1,v 2}) (h₃ : ed e₃={v 2,v 3})
    (h₄ : ed e₄={v 3,v 4}) (h₅ : ed e₅={v 4,v 5}) (h₆ : ed e₆={v 5,v 6})
    (hf₁ : e₁∈priceHigh h τ s) (hf₆ : e₆∈priceHigh h τ t)
    (hL : leftMatchingComponent ed (priceHigh h τ t) (priceHigh h τ u) C={e₂,e₄,e₆})
    (hG : g∈rightMatchingComponent ed (priceHigh h τ t) (priceHigh h τ u) C)
    (hgR : (ed g).card=2) (hg₀ : v 0∈ed g)
    (he₃ : e₃∈priceHigh h τ u) (he₅ : e₅∈priceHigh h τ u)
    (hMiss₁ : pointUncoveredHigh ed h τ (v 1) u)
    (hMiss₀ : pointUncoveredHigh ed h τ (v 0) t)
    (hRej : 0<loss ed (priceHigh h τ t) h g-h e₆/2)
    (hOrder : h e₆≤h e₁)
    (hP : Law ed P) (hT : 0<P t) (hU : 0<P u) (hh : ∀ j,0≤h j)
    (hne : ∀ j,(ed j).Nonempty) (hτ : 0<τ) (hσ : σ<1/4)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    samplingPivotComponent ed h τ s u e₁ hf₁∈actualDirtyComponents ed h τ σ Bad s u := by
  have HM (m : Finset E) (hm : 0<P m) : Matching ed (priceHigh h τ m) := by
    intro a ha b hb H
    exact hP.2.2 m hm a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 H
  have hB : g∈priceHigh h τ u := (matchingComponent_closures ed (priceHigh h τ t) (priceHigh h τ u) C).2.1 hG
  have hPhysical := sampled_closing_edge_is_actual_far_end ed (priceHigh h τ t) (priceHigh h τ u) C v hv
    e₂ e₃ e₄ e₅ e₆ g h₂ h₃ h₄ h₅ h₆ hL hG hgR hg₀ (hMiss₁ g hB) he₃ he₅ (HM u hU)
  have hB₁ := sampling_unique_blocker_when_endpoint_missing ed (priceHigh h τ u) e₁ g
    (v 0) (v 1) h₁ (HM u hU) hB hg₀ hMiss₁
  have hfV : v 6∈ed e₆ := by rw [h₆]; simp
  have hB₂ := sampling_unique_blocker_when_endpoint_missing ed (priceHigh h τ t) g e₆
    (v 6) (v 0) (hPhysical.trans (Finset.pair_comm _ _)) (HM t hT) hf₆ hfV hMiss₀
  unfold loss at hRej
  rw [hB₂,Finset.sum_singleton] at hRej
  have hP : h g<h e₁/2 := by linarith only [hRej,hOrder]
  exact opened_path_return_forces_dirty ed h τ σ P Bad s u e₁ g hf₁ hB hB₁ hP hτ hσ hU hTest hh hne

#print axioms actual_B6_cyclic_return_dirties_other
end
end FKS
