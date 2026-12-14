import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace Pratt
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem pratt_label_map_withDensity_pullback {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (f : α → β) (hf : Measurable f)
    (d : β → ℝ≥0∞) (hd : Measurable d) :
    (μ.withDensity (fun x => d (f x))).map f = (μ.map f).withDensity d := by
  refine Measure.ext_of_lintegral _ (fun g hg => ?_)
  rw [lintegral_map hg hf,
    lintegral_withDensity_eq_lintegral_mul μ (show Measurable (fun x=>d (f x)) from hd.comp hf) (show Measurable (fun x=>g (f x)) from hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  change (∫⁻ a, d (f a) * g (f a) ∂μ) = ∫⁻ a, (d * g) a ∂μ.map f
  exact (lintegral_map (hd.mul hg) hf).symm

#print axioms pratt_label_map_withDensity_pullback
end
end Pratt
