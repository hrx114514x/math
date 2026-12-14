import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Suite.FranklV10MaskedThreshold

namespace FranklV10MaskedUniformThreshold
open Set MeasureTheory ENNReal
noncomputable section

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

instance unitUniform_probability : IsProbabilityMeasure unitUniform := by
  constructor
  rw [unitUniform,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  norm_num

theorem unitUniform_le_fraction {x : ℝ} (hx : 0≤x) (hx' : x≤1) :
    unitUniform (Iic x)=ENNReal.ofReal x := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Icc 0 1=Icc 0 x := by
    ext u
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · rintro ⟨hxu,hu, _⟩
      exact ⟨hu,hxu⟩
    · rintro ⟨hu,hxu⟩
      exact ⟨hxu,hu,hxu.trans hx'⟩
  rw [he,Real.volume_Icc,sub_zero]

/-- Actual continuous shared-uniform excess probability. This checks
the geometric probability including endpoint ties and reversed thresholds. -/
theorem unitUniform_excess {x b : ℝ} (hx : x≤1) (hb : 0≤b) :
    unitUniform (Ioc b x)=ENNReal.ofReal (max (x-b) 0) := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Ioc]
  have he : Ioc b x ∩ Icc 0 1=Ioc b x :=
    inter_eq_left.mpr (fun _ h => ⟨hb.trans h.1.le,h.2.trans hx⟩)
  rw [he,Real.volume_Ioc]
  by_cases h : 0≤x-b
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),ENNReal.ofReal_zero]

/-- A random measurable threshold applied to a fresh independent
uniform has success mass equal to its mean threshold. -/
theorem mixed_threshold_success {K : Type*} [MeasurableSpace K] (μ : Measure K)
    [SFinite μ] (b : K→ℝ) (hb : Measurable b) (hb₀ : ∀ k,0≤b k) (hb₁ : ∀ k,b k≤1) :
    (μ.prod unitUniform) {w : K×ℝ | w.2≤b w.1} =
      ∫⁻ k,ENNReal.ofReal (b k) ∂μ := by
  have hs : MeasurableSet {w : K×ℝ | w.2≤b w.1} :=
    measurableSet_le measurable_snd (hb.comp measurable_fst)
  rw [Measure.prod_apply hs]
  apply lintegral_congr
  intro k
  exact unitUniform_le_fraction (hb₀ k) (hb₁ k)

end
end FranklV10MaskedUniformThreshold
#print axioms FranklV10MaskedUniformThreshold.unitUniform_excess
#print axioms FranklV10MaskedUniformThreshold.mixed_threshold_success
