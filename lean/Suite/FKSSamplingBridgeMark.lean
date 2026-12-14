import Suite.FKSSamplingBridgeDetour
import Suite.FKSSamplingActualStarOpen

namespace FKS
open scoped BigOperators
open SimpleGraph
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- In the bridge direction of an actual old six-path, the new clean
component on the v₁-missing event cannot consist only of two-edges. -/
theorem actual_opening_bridge_forces_higher_rank (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (t u : Finset E)
    (e₁ e₂ : E) (v₀ v₁ : V) (he : ed e₁={v₀,v₁}) (hv₁ : v₁∈ed e₂)
    (hf₂ : e₂∈priceHigh h τ t) (h₁ : τ≤h e₁) (hNe : e₁≠e₂)
    (hOnly : blockers ed (priceHigh h τ t) e₁={e₂})
    (hLow : lowInterference ed h τ t e₁≤σ*τ)
    (hBridge : (groundTwoGraph ed).IsBridge s(v₁,v₀))
    (hMiss : pointUncoveredHigh ed h τ v₁ u)
    (hRank : ∀ e,2≤(ed e).card) (hInj : Function.Injective ed)
    (hP : Law ed P) (hT : 0<P t) (hU : 0<P u)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hτ : 0<τ) (hσ : σ<1/5) (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (hClean : samplingPivotComponent ed h τ t u e₂ hf₂∉actualDirtyComponents ed h τ σ Bad t u) :
    ∃ q : ↥(priceHigh h τ t) ⊕ ↥(priceHigh h τ u),
      linkComponentMk ed (priceHigh h τ t) (priceHigh h τ u) q =
        samplingPivotComponent ed h τ t u e₂ hf₂ ∧ 3≤(ed (samplingTagLabel q)).card := by
  classical
  let a := priceHigh h τ t
  let b := priceHigh h τ u
  let C := samplingPivotComponent ed h τ t u e₂ hf₂
  let R := rightMatchingComponent ed a b C
  let q₂ : ↥a ⊕ ↥b := Sum.inl ⟨e₂,hf₂⟩
  have hR : R⊆b := (matchingComponent_closures ed a b C).2.1
  have hB (j : E) (hj : j∈b) : v₁∉ed j := hMiss j hj
  have hCover := actual_clean_flip_forces_unique_high_client ed h τ σ P Bad t u C e₁ e₂
    hh hne hτ hσ hT hU hClean hTest h₁
    (sampling_pivot_in_own_component ed h τ t u e₂ hf₂) hOnly hLow
  obtain ⟨g,hg,hgv₀⟩ := opening_path_flip_covers_missing_endpoint ed R e₁ v₀ v₁ he
    (fun j hj=>hB j (hR hj)) hCover
  obtain ⟨hgB,hgC⟩ := (mem_rightMatchingComponent ed a b C g).mp hg
  let qg : ↥a ⊕ ↥b := Sum.inr ⟨g,hgB⟩
  have hE₁ : v₁∈ed e₁ := by rw [he]; simp
  have hEa : e₁∉a := by
    intro hEa
    have HD := hP.2.2 t hT e₁ (Finset.mem_filter.mp hEa).1 e₂ (Finset.mem_filter.mp hf₂).1 hNe
    exact (Finset.disjoint_left.mp HD) hE₁ hv₁
  have hEb : e₁∉b := fun hEb=>hB _ hEb hE₁
  have hEx (q : ↥a ⊕ ↥b) (_ : linkComponentMk ed a b q=C) : samplingTagLabel q≠e₁ := by
    cases q with
    | inl q => exact fun H=>hEa (H ▸ q.property)
    | inr q => exact fun H=>hEb (H ▸ q.property)
  by_contra! HM
  have hTwo (q : ↥a ⊕ ↥b) (hq : linkComponentMk ed a b q=C) :
      (ed (samplingTagLabel q)).card=2 := by
    have H := HM q hq
    have Hr := hRank (samplingTagLabel q)
    omega
  have he' : ed e₁={v₁,v₀} := by simpa only [Finset.pair_comm] using he
  exact (actual_two_component_detour_not_bridge ed hInj a b C e₁ v₁ v₀ he'
    hTwo hEx q₂ qg rfl hgC hv₁ hgv₀) hBridge

#print axioms actual_opening_bridge_forces_higher_rank
end
end FKS
