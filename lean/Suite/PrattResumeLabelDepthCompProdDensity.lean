import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace Pratt
open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory
noncomputable section

theorem pratt_label_compProd_withDensity_left {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (d : α → ℝ≥0∞) (hd : Measurable d) :
    (μ.withDensity d).compProd κ = (μ.compProd κ).withDensity (fun x => d x.1) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hi : Measurable (fun a => ∫⁻ b, f (a,b) ∂κ a) :=
    Measurable.lintegral_kernel_prod_right (f := fun a b => f (a,b)) hf (κ := κ)
  rw [Measure.lintegral_compProd hf,
    lintegral_withDensity_eq_lintegral_mul μ hd hi,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun x : α × β => d x.1) from hd.comp measurable_fst) hf,
    Measure.lintegral_compProd (show Measurable ((fun x : α × β => d x.1) * f) from (hd.comp measurable_fst).mul hf)]
  exact lintegral_congr fun a => (lintegral_const_mul'' (d a) ((hf.comp measurable_prodMk_left).aemeasurable)).symm

#print axioms pratt_label_compProd_withDensity_left
end
end Pratt
