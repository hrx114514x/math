import Suite.FKSSamplingStableMarginAlgebra

namespace FKS
open scoped BigOperators ENNReal
open Set MeasureTheory
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
noncomputable section

def samplingToleranceInterval : Set ℝ := Icc (1/100) (1/50)

theorem sampling_tolerance_width : volume.real samplingToleranceInterval=1/100 := by
  rw [measureReal_def,samplingToleranceInterval,Real.volume_Icc,ENNReal.toReal_ofReal] <;> norm_num

theorem sampling_tolerance_finite : volume samplingToleranceInterval<⊤ := by
  rw [samplingToleranceInterval,Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem integrable_sampling_tolerance_event {S : Set ℝ} (hs : MeasurableSet S)
    (hSub : S⊆samplingToleranceInterval) (c : ℝ) :
    Integrable (S.indicator (fun _=>c)) volume :=
  (integrable_indicator_iff hs).mpr (integrableOn_const.mpr
    (Or.inr ((measure_mono hSub).trans_lt sampling_tolerance_finite)))

/-- The actual continuous averaging can select just one acceptable
tolerance. Nothing needs to be integrated over the discrete cost
classification at that selected tolerance. -/
theorem sampling_select_one_tolerance (F : ℝ→ℝ) (hF : Integrable F volume)
    (h0 : ∀ l,0≤F l) (B : ℝ) (hB : 0<B) (hInt : (∫ l,F l)≤B/100) :
    ∃ l∈samplingToleranceInterval,F l≤2*B := by
  classical
  by_contra! hAll
  let J := samplingToleranceInterval
  let Z := J.indicator (fun _ => 2*B)
  have hI : ∀ l, Z l≤F l := by
    intro l
    by_cases HL : l∈J
    · simpa only [Z,Set.indicator_of_mem HL] using (hAll l HL).le
    · simpa [Z,Set.indicator,HL] using h0 l
  have hZ := integrable_sampling_tolerance_event (S:=J) measurableSet_Icc (Set.Subset.rfl) (2*B)
  have H := integral_mono hZ hF hI
  change (∫ l,J.indicator (fun _=>2*B) l)≤_ at H
  rw [integral_indicator_const _ (show MeasurableSet J from measurableSet_Icc),smul_eq_mul,
    show volume.real J=1/100 from sampling_tolerance_width] at H
  linarith only [hInt,H,hB]

theorem sampling_boundary_event_measurable {J : Type} (Q : Finset J) (offset : J→ℝ)
    (τ σ : ℝ) (hτ : 0<τ) :
    MeasurableSet (thresholdBoundaryEvent Q offset τ σ) := by
  let F (j : J) := Ico (offset j/τ-20*σ) (offset j/τ)
  have HE : thresholdBoundaryEvent Q offset τ σ=
      samplingToleranceInterval∩⋃ j∈Q,F j := by
    ext l
    change (l∈samplingToleranceInterval ∧ ∃ j∈Q,l*τ<offset j ∧ offset j≤(l+20*σ)*τ) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    exact ⟨fun ⟨hj,H⟩=>⟨hj,(threshold_boundary_time_iff hτ).mp H⟩,fun ⟨hj,H⟩=>⟨hj,(threshold_boundary_time_iff hτ).mpr H⟩⟩
  rw [HE]
  exact measurableSet_Icc.inter (Finset.measurableSet_biUnion Q (fun _ _=>measurableSet_Ico))

theorem sampling_boundary_event_in_window {J : Type} (Q : Finset J) (offset : J→ℝ)
    (τ σ : ℝ) : thresholdBoundaryEvent Q offset τ σ⊆samplingToleranceInterval :=
  fun _ H=>H.1

#print axioms sampling_select_one_tolerance
#print axioms sampling_boundary_event_measurable
end
end FKS
