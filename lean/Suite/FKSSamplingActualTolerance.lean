import Suite.FKSSamplingBoundaryTolerancePick

namespace FKS
open scoped BigOperators ENNReal
open Set MeasureTheory
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingActualBoundarySet (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ) (s t : Finset E)
    (offset : highComponentVertex h τ s t → ℝ)
    (C : highComponentType ed h τ s t) : Set ℝ :=
  thresholdBoundaryEvent (actualComponentVertices ed (priceHigh h τ s) (priceHigh h τ t) C)
    offset τ σ

def samplingActualBoundaryNumber (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ) (s t : Finset E)
    (offset : highComponentVertex h τ s t → ℝ) (ℓ : ℝ) : ℝ := open Classical in
  (((actualNontrivialComponents ed h τ s t).filter
     (fun C=>ℓ∈samplingActualBoundarySet ed h τ σ s t offset C)).card:ℝ)

theorem sampling_actual_boundary_as_indicators (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ)
    (s t : Finset E) (off : highComponentVertex h τ s t → ℝ) (ℓ : ℝ) :
    samplingActualBoundaryNumber ed h τ σ s t off ℓ =
      ∑ C∈actualNontrivialComponents ed h τ s t,
        (samplingActualBoundarySet ed h τ σ s t off C).indicator (fun _=>(1:ℝ)) ℓ := by
  classical
  unfold samplingActualBoundaryNumber
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro C _
  by_cases H : ℓ∈samplingActualBoundarySet ed h τ σ s t off C <;> simp [H,Set.indicator]

/-- A concrete tolerance inside the prescribed interval with at most
twice the average boundary-component budget. It works uniformly over
all pairs without assuming their classifications are independent. -/
theorem actual_sampling_choose_boundary_tolerance (ed : E → Finset V) (h : E → ℝ)
    (τ σ : ℝ) (p : Finset E → ℝ) (hp : ∀ m,0 ≤ p m)
    (offset : ∀ s t : Finset E,highComponentVertex h τ s t → ℝ)
    (hτ : 0<τ) (hσ : 0<σ) (hL : 0<samplingMeanNontrivialNu ed h τ p) :
    ∃ ℓ∈samplingToleranceInterval, independentMean p (fun s t=>
      samplingActualBoundaryNumber ed h τ σ s t (offset s t) ℓ) ≤ 
      14000*σ*samplingMeanNontrivialNu ed h τ p := by
  classical
  let Q (s t : Finset E) := actualNontrivialComponents ed h τ s t
  let A (s t : Finset E) (C : highComponentType ed h τ s t) := samplingActualBoundarySet ed h τ σ s t (offset s t) C
  let F (ℓ : ℝ) : ℝ := independentMean p (fun s t=>samplingActualBoundaryNumber ed h τ σ s t (offset s t) ℓ)
  let B := 7000*σ*samplingMeanNontrivialNu ed h τ p
  have hMeas (s t : Finset E) (C : highComponentType ed h τ s t) : MeasurableSet (A s t C) :=
    sampling_boundary_event_measurable _ _ _ _ hτ
  have hII (s t : Finset E) (C : highComponentType ed h τ s t) :
      Integrable ((A s t C).indicator (fun _=>(1:ℝ))) volume :=
    integrable_sampling_tolerance_event (hMeas s t C) (sampling_boundary_event_in_window _ _ _ _) 1
  have hF (ℓ : ℝ) : F ℓ=∑ s,∑ t,p s*p t*(∑ C∈Q s t,(A s t C).indicator (fun _=>(1:ℝ)) ℓ) := by
    simp only [F,independentMean,sampling_actual_boundary_as_indicators,Q,A]
  have hFA : F=(fun ℓ=>∑ s,∑ t,p s*p t*(∑ C∈Q s t,(A s t C).indicator (fun _=>(1:ℝ)) ℓ)) := funext hF
  have hFI : Integrable F volume := by
    rw [hFA]
    exact integrable_finset_sum _ (fun s _=>integrable_finset_sum _ (fun t _=>
      (integrable_finset_sum _ (fun C _=>hII s t C)).const_mul _))
  have hF0 (ℓ : ℝ) : 0 ≤ F ℓ := by
    rw [hF]
    exact Finset.sum_nonneg (fun s _=>Finset.sum_nonneg (fun t _=>
      mul_nonneg (mul_nonneg (hp s) (hp t)) (Finset.sum_nonneg (fun C _=>Set.indicator_nonneg (by simp) _))))
  have hInt0 : (∫ ℓ,F ℓ)=∑ s,∑ t,p s*p t*(∑ C∈Q s t,volume.real (A s t C)) := by
    simp_rw [hF]
    rw [integral_finset_sum _ (fun s _=>integrable_finset_sum _ (fun t _=>
      (integrable_finset_sum _ (fun C _=>hII s t C)).const_mul _))]
    apply Finset.sum_congr rfl
    intro s _
    rw [integral_finset_sum _ (fun t _=>(integrable_finset_sum _ (fun C _=>hII s t C)).const_mul _)]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_const_mul,integral_finset_sum _ (fun C _=>hII s t C)]
    congr 1
    apply Finset.sum_congr rfl
    intro C _
    rw [integral_indicator_const _ (hMeas s t C),smul_eq_mul,mul_one]
  have hInt1 : (∫ ℓ,F ℓ)=(1/100)*independentMean p (fun s t=>
      ∑ C∈Q s t,boundaryComponentMean ed h τ σ s t (offset s t) C) := by
    rw [hInt0,← sample_mean_scale]
    unfold independentMean
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    change volume.real (A s t C)=(1/100)*((volume.real (A s t C))/(1/100))
    ring
  have hAvg := actual_boundary_components_mean ed h τ σ p hp offset hτ hσ.le
  change independentMean p (fun s t=>∑ C∈Q s t,boundaryComponentMean ed h τ σ s t (offset s t) C) ≤ B at hAvg
  have hInt : (∫ ℓ,F ℓ) ≤ B/100 := by
    rw [hInt1]
    linarith only [hAvg]
  obtain ⟨ℓ,hℓ,HL⟩ := sampling_select_one_tolerance F hFI hF0 B (by positivity) hInt
  exact ⟨ℓ,hℓ,by convert HL using 1 <;> unfold B <;> ring⟩

#print axioms actual_sampling_choose_boundary_tolerance
end
end FKS
