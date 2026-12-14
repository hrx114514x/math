import Suite.FranklV10MaskedIntegratedBenchmark
import Suite.FranklV10MaskedThresholdProcess
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace FranklV10MaskedRealBenchmark
open Finset MeasureTheory FranklV10MaskedIntegratedBenchmark FranklV10MaskedThresholdProcess
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace K]

def probReal (b : K→ℝ) (v : I→Bool) (t : I→K) :=
  ∏ i,bernoulliMass (b (t i)) (v i)

theorem probReal_measurable (b : K→ℝ) (hb : Measurable b) (v : I→Bool) :
    Measurable (probReal b v) := by
  unfold probReal
  apply Finset.measurable_prod
  intro i _
  cases hi : v i
  · simpa only [hi,bernoulliMass,Bool.false_eq_true,if_false] using measurable_const.sub (hb.comp (measurable_pi_apply i))
  · simpa only [hi,bernoulliMass,if_true] using hb.comp (measurable_pi_apply i)

theorem probReal_unit (b : K→ℝ) (hb₀ : ∀ k,0≤b k) (hb₁ : ∀ k,b k≤1) (v : I→Bool) (t : I→K) :
    probReal b v t∈Set.Icc (0:ℝ) 1 := by
  have he (i : I) : bernoulliMass (b (t i)) (v i)∈Set.Icc (0:ℝ) 1 := by
    cases hi : v i
    · exact ⟨sub_nonneg.mpr (hb₁ _),sub_le_self _ (hb₀ _)⟩
    · exact ⟨hb₀ _,hb₁ _⟩
  exact ⟨prod_nonneg (fun i _ => (he i).1),prod_le_one (fun i _ => (he i).1) (fun i _ => (he i).2)⟩

/-- Real valued benchmark identity, with β the ordinary integral of
the site threshold rather than an extended-real placeholder. -/
theorem real_integrated_benchmark_mask (μ : Measure K) [IsProbabilityMeasure μ]
    (b : K→ℝ) (hb : Measurable b) (hb₀ : ∀ k,0≤b k) (hb₁ : ∀ k,b k≤1) (v : I→Bool) :
    (∫ t : I→K,probReal b v t ∂(Measure.pi fun _ => μ)) =
      ∏ i : I,bernoulliMass (∫ k,b k ∂μ) (v i) := by
  let β := ∫ k,b k ∂μ
  let μP := Measure.pi (fun _ : I => μ)
  have hbI : Integrable b μ := (integrable_const (1:ℝ)).mono' hb.aestronglyMeasurable
    (ae_of_all μ (fun k => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb₀ k)] using hb₁ k))
  have hβ₀ : 0≤β := integral_nonneg hb₀
  have hβ₁ : β≤1 := by
    have h := integral_mono hbI (integrable_const (1:ℝ)) hb₁
    simpa [β] using h
  have hβ : (∫⁻ k,ENNReal.ofReal (b k) ∂μ)=ENNReal.ofReal β :=
    (ofReal_integral_eq_lintegral_ofReal hbI (ae_of_all μ hb₀)).symm
  have hterm (r : ℝ) (hr : 0≤r) (w : Bool) :
      (if w then ENNReal.ofReal r else 1-ENNReal.ofReal r)=ENNReal.ofReal (bernoulliMass r w) := by
    cases w
    · simp only [bernoulliMass,Bool.false_eq_true,if_false,ENNReal.ofReal_sub _ hr,ENNReal.ofReal_one]
    · rfl
  have h₁ (t : I→K) :
      (∏ i : I,if v i then ENNReal.ofReal (b (t i)) else 1-ENNReal.ofReal (b (t i))) =
        ENNReal.ofReal (probReal b v t) := by
    have he (i : I) : 0≤bernoulliMass (b (t i)) (v i) := by
      cases hv : v i
      · exact sub_nonneg.mpr (hb₁ _)
      · exact hb₀ _
    simp_rw [hterm _ (hb₀ _)]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => he i)).symm
  have h₂ :
      (∏ i : I,if v i then ENNReal.ofReal β else 1-ENNReal.ofReal β) =
        ENNReal.ofReal (∏ i : I,bernoulliMass β (v i)) := by
    have he (i : I) : 0≤bernoulliMass β (v i) := by
      cases hv : v i
      · exact sub_nonneg.mpr hβ₁
      · exact hβ₀
    simp_rw [hterm _ hβ₀]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => he i)).symm
  have hh := integrated_benchmark_mask μ b hb hb₀ hb₁ v
  rw [hβ,h₂] at hh
  simp only [h₁] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μP (fun t => (probReal_unit b hb₀ hb₁ v t).1))
    (probReal_measurable b hb v).aestronglyMeasurable,hh,ENNReal.toReal_ofReal]
  apply prod_nonneg
  intro i _
  cases hv : v i
  · exact sub_nonneg.mpr hβ₁
  · exact hβ₀

end
end FranklV10MaskedRealBenchmark
#print axioms FranklV10MaskedRealBenchmark.real_integrated_benchmark_mask
