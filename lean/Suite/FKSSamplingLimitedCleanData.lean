import Suite.FKSGroupGainActualComponentData
import Suite.FKSSamplingB4Probability

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual clean geometry and no isolates derived from the finite MOVE
LIST tests, not global near-maximality over every matching. The post
test is explicitly the high-label insertion promised by that list. -/
theorem sampling_actual_limited_clean_component_data (ed : E → Finset V) (h : E → ℝ)
    (τ σ : ℝ) (P : Finset E → ℝ) (Bad : Finset E → Prop) (s t : Finset E)
    (C : highComponentType ed h τ s t) (hs : 0<P s) (ht : 0<P t)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hTest : SamplingTests ed h P Bad τ (σ*τ))
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty) (hτ : 0<τ) (hσ : σ<1/2) :
    let a := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    let b := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    GainCleanComponent ed h τ σ s t a b ∧
    (∀ e : GainHighLabelType h τ,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e.val},h u) ≤ 
      (∑ u∈s,h u)+σ*τ) ∧
    (∀ e : GainHighLabelType h τ,(∑ u∈insertionMove ed (samplingFlip ed h τ t b a) {e.val},h u) ≤ 
      (∑ u∈t,h u)+σ*τ) ∧
    a.biUnion (blockers ed (priceHigh h τ t))=b ∧
    b.biUnion (blockers ed (priceHigh h τ s))=a := by
  classical
  intro a b
  let S := priceHigh h τ s
  let T := priceHigh h τ t
  let C' := swappedSamplingComponent ed S T C
  obtain ⟨ha,hb,hCL,hCR⟩ := matchingComponent_closures ed S T C
  obtain ⟨hL,hF,hB,hP⟩ := clean_actual_component_conditions ed h τ σ P Bad s t C hs ht hClean hTest
  have hClean' : C'∉actualDirtyComponents ed h τ σ Bad t s :=
    fun H=>hClean ((sampled_dirty_component_swap ed h τ σ Bad s t C).mpr H)
  have hLeft : leftMatchingComponent ed T S C'=b := swapped_sampling_component_left ed S T C
  have hRight : rightMatchingComponent ed T S C'=a := swapped_sampling_component_right ed S T C
  have hPost' := (clean_actual_component_conditions ed h τ σ P Bad t s C' ht hs hClean' hTest).2.2.2
  rw [hLeft,hRight] at hPost'
  have hNoL (e : E) (he : e∈a) : (blockers ed T e).Nonempty := by
    obtain ⟨g,hg,H⟩ := actual_clean_high_pivot_has_incoming ed h τ σ P Bad s t C e he ht hClean hτ hσ hh hne hTest
    exact ⟨g,Finset.mem_filter.mpr ⟨hb hg,H⟩⟩
  have hNoR (e : E) (he : e∈b) : (blockers ed S e).Nonempty := by
    have hef : e∈leftMatchingComponent ed T S C' := by rwa [hLeft]
    obtain ⟨g,hg,H⟩ := actual_clean_high_pivot_has_incoming ed h τ σ P Bad t s C' e hef hs hClean' hτ hσ hh hne hTest
    rw [hRight] at hg
    exact ⟨g,Finset.mem_filter.mpr ⟨ha hg,H⟩⟩
  obtain ⟨hUnion₁,hUnion₂⟩ := gain_actual_component_no_isolates_of_usable ed S T C hNoL hNoR
  exact ⟨⟨ha,hb,hCR,hCL,hL,hF,hB⟩,fun e=>hP e.val (Finset.mem_filter.mp e.property).2,
    fun e=>hPost' e.val (Finset.mem_filter.mp e.property).2,hUnion₁,hUnion₂⟩

#print axioms sampling_actual_limited_clean_component_data
end
end FKS
