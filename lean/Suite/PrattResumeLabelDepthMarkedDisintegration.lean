import Suite.PrattResumeLabelDepthFirstMarginalLimit
import Suite.PrattResumeLabelUnitUniformQuantileLaw
import Mathlib.Probability.Kernel.Disintegration.Integral
namespace Pratt
open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelMarkedRealExtension (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ)) : Measure (ℝ×ℝ) :=
  (ν:Measure (Icc (0:ℝ) 1×ℝ)).map (fun z=>(z.1.val,z.2))

instance (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ)) :
    IsProbabilityMeasure (prattLabelMarkedRealExtension ν) := by
  unfold prattLabelMarkedRealExtension
  apply isProbabilityMeasure_map
  exact ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).aemeasurable

theorem pratt_label_marked_real_extension_first (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure (Icc (0:ℝ) 1×ℝ))
      {z | z.1.val≤t}=ENNReal.ofReal t) :
    (prattLabelMarkedRealExtension ν).fst=prattUnitUniform := by
  apply Measure.ext_of_Iic
  intro t
  have hm : Measurable (fun z : Icc (0:ℝ) 1×ℝ=>(z.1.val,z.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  rw [Measure.fst_apply measurableSet_Iic,prattLabelMarkedRealExtension,Measure.map_apply hm
    (measurable_fst measurableSet_Iic)]
  change (ν:Measure (Icc (0:ℝ) 1×ℝ)) {z | z.1.val≤t}=prattUnitUniform (Iic t)
  by_cases h : t<0
  · have hF : {z : Icc (0:ℝ) 1×ℝ | z.1.val≤t}=∅ := by
      ext z
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun ht=>not_lt_of_ge (z.1.property.1.trans ht) h
    have hE : Iic t∩Ioo (0:ℝ) 1=∅ := by
      ext z
      simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_empty_iff_false,iff_false]
      exact fun hz=>not_lt_of_ge (hz.2.1.le.trans hz.1) h
    rw [hF,measure_empty,prattUnitUniform,Measure.restrict_apply measurableSet_Iic,hE,measure_empty]
  · by_cases h' : t<1
    · have hE : Iic t∩Ioo (0:ℝ) 1=Ioc 0 t := by
        ext z
        simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
        constructor
        · exact fun hz=>⟨hz.2.1,hz.1⟩
        · exact fun hz=>⟨hz.2,hz.1,hz.2.trans_lt h'⟩
      rw [hCDF t (le_of_not_gt h) h'.le,prattUnitUniform,Measure.restrict_apply measurableSet_Iic,
        hE,Real.volume_Ioc,sub_zero]
    · have ht : 1≤t := le_of_not_gt h'
      have hE : Iic t∩Ioo (0:ℝ) 1=Ioo (0:ℝ) 1 :=
        inter_eq_right.mpr (fun z hz=>hz.2.le.trans ht)
      have hF : {z : Icc (0:ℝ) 1×ℝ | z.1.val≤t}=univ := eq_univ_of_forall (fun z=>z.1.property.2.trans ht)
      rw [hF,measure_univ,prattUnitUniform,Measure.restrict_apply measurableSet_Iic,hE,
        Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]

def prattLabelMarkedConditional (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ)) :
    Kernel ℝ ℝ := (prattLabelMarkedRealExtension ν).condKernel

theorem pratt_label_marked_disintegration (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure (Icc (0:ℝ) 1×ℝ))
      {z | z.1.val≤t}=ENNReal.ofReal t) :
    let JL := prattLabelMarkedRealExtension ν
    let ρ := prattLabelMarkedConditional ν
    IsMarkovKernel ρ ∧ prattUnitUniform.compProd ρ=JL := by
  dsimp only
  constructor
  · unfold prattLabelMarkedConditional
    infer_instance
  · rw [←pratt_label_marked_real_extension_first ν hCDF]
    unfold prattLabelMarkedConditional
    exact (prattLabelMarkedRealExtension ν).disintegrate _

theorem pratt_label_marked_disintegration_integral (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure (Icc (0:ℝ) 1×ℝ))
      {z | z.1.val≤t}=ENNReal.ofReal t) (F : ℝ×ℝ→ℝ)
    (hF : Integrable F (prattLabelMarkedRealExtension ν)) :
    (∫ v,∫ y,F (v,y) ∂prattLabelMarkedConditional ν v ∂prattUnitUniform)=
      ∫ z,F z ∂prattLabelMarkedRealExtension ν := by
  rw [←pratt_label_marked_real_extension_first ν hCDF]
  exact Measure.integral_condKernel hF

#print axioms pratt_label_marked_disintegration
#print axioms pratt_label_marked_disintegration_integral
end
end Pratt
