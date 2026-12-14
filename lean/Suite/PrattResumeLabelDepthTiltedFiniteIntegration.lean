import Suite.PrattResumeLabelDepthConditionalProductDisintegrates
import Suite.PrattResumeLabelDepthCompProdDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace Pratt
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem pratt_label_finite_tilted_conditional_integral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ)
    (d : (Fin n → α) → ℝ) (hd : Measurable d) (hd0 : ∀ v, 0 ≤ d v)
    (ζ : Measure (Fin n → α)) [IsProbabilityMeasure ζ]
    (hζ : ζ = (Measure.pi (fun _ : Fin n => μ)).withDensity (fun v => ENNReal.ofReal (d v)))
    (G : (Fin n → α × β) → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ x, |G x| ≤ C) :
    (∫ x, d (fun i => (x i).1) * G x ∂Measure.pi (fun _ : Fin n => μ.compProd κ)) =
      ∫ v, (∫ z, G (fun i => (v i,z i)) ∂Measure.pi (fun i : Fin n => κ (v i))) ∂ζ := by
  let μn := Measure.pi (fun _ : Fin n => μ)
  let K : Kernel (Fin n → α) (Fin n → β) := prattLabelFiniteConditionalKernel κ
  let J (x : (Fin n→α) × (Fin n→β)) (i : Fin n) := (x.1 i,x.2 i)
  have hJ : Measurable J :=
    measurable_pi_iff.mpr (fun i=>((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hdJ : Measurable (fun x : Fin n → α × β => d (fun i => (x i).1)) :=
    hd.comp (measurable_pi_iff.mpr (fun i => measurable_fst.comp (measurable_pi_apply i)))
  have hmap := pratt_label_finite_conditional_product_disintegrates μ κ n
  change (μn.compProd K).map J = _ at hmap
  rw [←hmap, integral_map hJ.aemeasurable (hdJ.mul hG).aestronglyMeasurable]
  change (∫ x, d x.1 * G (J x) ∂μn.compProd K) = _
  have hGJ : Measurable (fun x => G (J x)) := hG.comp hJ
  have hE : Measurable (fun x : (Fin n→α) × (Fin n→β) => ENNReal.ofReal (d x.1)) :=
    (hd.comp measurable_fst).ennreal_ofReal
  have hD := pratt_label_compProd_withDensity_left μn K (fun v => ENNReal.ofReal (d v)) hd.ennreal_ofReal
  change (μn.withDensity (fun v => ENNReal.ofReal (d v))).compProd K = _ at hD
  rw [← show (∫ x, G (J x) ∂(μn.compProd K).withDensity (fun x => ENNReal.ofReal (d x.1))) =
      ∫ x, d x.1 * G (J x) ∂μn.compProd K by
    rw [integral_withDensity_eq_integral_toReal_smul hE
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]; simp [hd0],
    ← hD, ← hζ]
  have hI : Integrable (fun x => G (J x)) (ζ.compProd K) :=
    (integrable_const C).mono' hGJ.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC (J x)))
  rw [Measure.integral_compProd hI]
  congr 1


#print axioms pratt_label_finite_tilted_conditional_integral
end
end Pratt
