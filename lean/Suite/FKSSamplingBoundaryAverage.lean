import Suite.FKSSamplingBoundaryMeasure
import Suite.FKSSamplingDirtyMean
import Suite.FKSSamplingTolerantAssignment

namespace FKS
open scoped BigOperators
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

abbrev highComponentType (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E) :=
  MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)

abbrev highComponentVertex (h : E→ℝ) (τ : ℝ) (s t : Finset E) :=
  ↥(priceHigh h τ s) ⊕ ↥(priceHigh h τ t)

def twowayHighNu (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s t : Finset E)
    (C : highComponentType ed h τ s t) : ℝ :=
  2*((actualComponentLinks ed (priceHigh h τ s) (priceHigh h τ t) C).card:ℝ)-
    (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card

def actualNontrivialComponents (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s t : Finset E) : Finset (highComponentType ed h τ s t) :=
  (listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t)).filter
    (fun C => 3≤(actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C).card)

def boundaryComponentMean (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (s t : Finset E) (off : highComponentVertex h τ s t→ℝ)
    (C : highComponentType ed h τ s t) : ℝ :=
  volume.real (thresholdBoundaryEvent
    (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C) off τ σ)/(1/100)

theorem tolerant_offsets_dont_depend_on_tolerance (ed : E→Finset V) (h : E→ℝ)
    (s : Finset E) (τ σ ℓ ℓ' : ℝ)
    (D : TolerantSamplingDraw ed h s τ σ ℓ)
    (D' : TolerantSamplingDraw ed h s τ σ ℓ') (H : D.active=D'.active) (e : E) :
    D.offset e=D'.offset e := by
  classical
  have hU : D.usable e↔D'.usable e := by simp only [TolerantSamplingDraw.usable,H]
  by_cases G : D.usable e
  · have g := D.pivot_spec e G
    have g' := D'.pivot_spec e (hU.mp G)
    have hEQ := le_antisymm (g'.2 _ g.1) (g.2 _ g'.1)
    simp [TolerantSamplingDraw.offset,hEQ]
  · have G' : ¬D'.usable e := fun X=>G (hU.mpr X)
    simp [TolerantSamplingDraw.offset,TolerantSamplingDraw.pivot,G,G']

/-- Average actual high-link components over both independent samples
and a continuous uniform tolerance. The sum may include every nontrivial
component, so this also bounds the clean boundary subcount. -/
theorem actual_boundary_components_mean (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (p : Finset E→ℝ) (hp : ∀ m,0≤p m)
    (offset : ∀ s t : Finset E,highComponentVertex h τ s t→ℝ)
    (hτ : 0<τ) (hσ : 0≤σ) :
    independentMean p (fun s t=>∑ C∈actualNontrivialComponents ed h τ s t,
      boundaryComponentMean ed h τ σ s t (offset s t) C) ≤ 7000*σ*
      independentMean p (fun s t=>∑ C∈actualNontrivialComponents ed h τ s t,
        twowayHighNu ed h τ s t C) := by
  rw [← sample_mean_scale]
  unfold independentMean
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp s) (hp t))
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C HC
  exact actual_component_boundary_uniform_bound ed (priceHigh h τ s) (priceHigh h τ t)
    C (Finset.mem_filter.mp HC).2 (offset s t) τ σ hτ hσ

#print axioms tolerant_offsets_dont_depend_on_tolerance
#print axioms actual_boundary_components_mean
end
end FKS
