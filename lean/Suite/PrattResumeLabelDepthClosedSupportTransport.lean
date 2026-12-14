import Suite.PrattResumeLabelDepthMarkedDisintegration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelClampUnit (x : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem pratt_label_clamp_unit_exact (v : Icc (0:ℝ) 1) : prattLabelClampUnit v.val = v := by
  apply Subtype.ext
  exact (congrArg (max (0:ℝ)) (min_eq_right v.property.2)).trans (max_eq_right v.property.1)

theorem pratt_label_clamp_unit_measurable : Measurable prattLabelClampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable.subtype_mk

def prattLabelUnitUniformSubtype : Measure (Icc (0:ℝ) 1) :=
  prattUnitUniform.map prattLabelClampUnit

instance : IsProbabilityMeasure prattLabelUnitUniformSubtype :=
  isProbabilityMeasure_map pratt_label_clamp_unit_measurable.aemeasurable

theorem pratt_label_uniform_ae_clamp_exact :
    ∀ᵐ v ∂prattUnitUniform, (prattLabelClampUnit v).val=v := by
  unfold prattUnitUniform
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact congrArg Subtype.val (pratt_label_clamp_unit_exact ⟨v,hv.1.le,hv.2.le⟩)

def prattLabelClosedMarkedKernel (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ)) :
    Kernel (Icc (0:ℝ) 1) ℝ :=
  (prattLabelMarkedConditional ν).comap Subtype.val measurable_subtype_coe

instance (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ)) :
    IsMarkovKernel (prattLabelClosedMarkedKernel ν) := by
  unfold prattLabelClosedMarkedKernel prattLabelMarkedConditional
  infer_instance

theorem pratt_label_marked_subtype_disintegration (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure (Icc (0:ℝ) 1×ℝ))
      {z | z.1.val≤t}=ENNReal.ofReal t) :
    prattLabelUnitUniformSubtype.compProd (prattLabelClosedMarkedKernel ν) = ν := by
  let κ := prattLabelMarkedConditional ν
  letI : IsMarkovKernel κ := by unfold κ prattLabelMarkedConditional; infer_instance
  have hκ : prattUnitUniform.compProd κ=prattLabelMarkedRealExtension ν :=
    (pratt_label_marked_disintegration ν hCDF).2
  let j (x : ℝ × ℝ) := (prattLabelClampUnit x.1,x.2)
  have hj : Measurable j := (pratt_label_clamp_unit_measurable.comp measurable_fst).prodMk measurable_snd
  have hJ : (prattLabelMarkedRealExtension ν).map j = (ν : Measure (Icc (0:ℝ) 1×ℝ)) := by
    unfold prattLabelMarkedRealExtension
    have hj' : Measurable (fun z : Icc (0:ℝ) 1×ℝ => (z.1.val,z.2)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hj hj']
    have he : j ∘ (fun z : Icc (0:ℝ) 1×ℝ => (z.1.val,z.2)) = id := by
      funext z
      simp [j,pratt_label_clamp_unit_exact]
    rw [he,Measure.map_id]
  rw [←hJ,←hκ]
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  rw [Measure.lintegral_compProd hf, lintegral_map hf hj,
    Measure.lintegral_compProd (show Measurable (fun z => f (j z)) from hf.comp hj)]
  unfold prattLabelUnitUniformSubtype
  rw [lintegral_map (Measurable.lintegral_kernel_prod_right (f := fun a b => f (a,b)) hf
      (κ := prattLabelClosedMarkedKernel ν)) pratt_label_clamp_unit_measurable]
  apply lintegral_congr_ae
  filter_upwards [pratt_label_uniform_ae_clamp_exact] with a ha
  rw [show prattLabelClosedMarkedKernel ν (prattLabelClampUnit a) = κ a by
    unfold prattLabelClosedMarkedKernel
    rw [Kernel.comap_apply,ha]]
  try rfl

#print axioms pratt_label_marked_subtype_disintegration
end
end Pratt
