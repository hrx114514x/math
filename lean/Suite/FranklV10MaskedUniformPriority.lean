import Suite.FranklV10MaskedUniformThreshold

namespace FranklV10MaskedUniformPriority
open Set MeasureTheory ENNReal
open FranklV10MaskedUniformThreshold
noncomputable section
variable {I K : Type*} [Fintype I] [MeasurableSpace K]

def successEvent (b : K→ℝ) : Set (K×ℝ) := {w | w.2≤b w.1}
def outcomeEvent (b : K→ℝ) (yes : Bool) : Set (K×ℝ) :=
  if yes then successEvent b else (successEvent b)ᶜ

/-- Genuine independent (priority, fresh uniform) pairs give an exactly
independently selected comparison mask at the mean threshold, for any
measurable priority threshold. No independence is asserted between the
comparison mask and the adaptively generated first mask. -/
theorem uniform_priority_comparison_mask (μ : Measure K) [IsProbabilityMeasure μ]
    (b : K→ℝ) (hb : Measurable b) (hb₀ : ∀ k,0≤b k) (hb₁ : ∀ k,b k≤1)
    (v : I→Bool) :
    let β := ∫⁻ k,ENNReal.ofReal (b k) ∂μ
    (Measure.pi (fun _ : I => μ.prod unitUniform)) (Set.pi univ (fun i => outcomeEvent b (v i))) =
      ∏ i : I,(if v i then β else 1-β) := by
  dsimp only
  rw [Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  have hs : MeasurableSet (successEvent b) :=
    measurableSet_le measurable_snd (hb.comp measurable_fst)
  have hp : (μ.prod unitUniform) (successEvent b)=∫⁻ k,ENNReal.ofReal (b k) ∂μ :=
    mixed_threshold_success μ b hb hb₀ hb₁
  cases h : v i
  · simp only [h,outcomeEvent,Bool.false_eq_true,if_false]
    rw [measure_compl hs (measure_ne_top _ _),measure_univ,hp]
  · simpa only [h,outcomeEvent,if_true] using hp

end
end FranklV10MaskedUniformPriority
#print axioms FranklV10MaskedUniformPriority.uniform_priority_comparison_mask
