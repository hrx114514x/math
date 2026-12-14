import Suite.PrattResumeLabelDepthGEMMassDensityTransport
import Suite.PrattResumeLabelDepthConditionalProductDisintegrates
import Suite.PrattResumeLabelDepthCompProdDensity
import Suite.PrattResumeLabelDepthSamplingModelMeasure
namespace Pratt
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelGEMMarkedFiniteLaw (k : ℕ) (ν : ProbabilityMeasure PrattMarkSpace) :
    Measure (Fin k → PrattMarkSpace) :=
  ((prattLabelGEMFiniteMassLaw k).compProd
    (prattLabelFiniteConditionalKernel (ι:=Fin k) (prattLabelClosedMarkedKernel ν))).map
      (fun z : (Fin k→Icc (0:ℝ) 1)×(Fin k→ℝ) => fun i => (z.1 i,z.2 i))

theorem pratt_label_finite_mark_pairing_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (k : ℕ) :
    Measurable (fun z : (Fin k→α)×(Fin k→β) => fun i => (z.1 i,z.2 i)) :=
  measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

instance (k : ℕ) (ν : ProbabilityMeasure PrattMarkSpace) :
    IsProbabilityMeasure (prattLabelGEMMarkedFiniteLaw k ν) :=
  isProbabilityMeasure_map (pratt_label_finite_mark_pairing_measurable (α:=Icc (0:ℝ) 1) (β:=ℝ) k).aemeasurable

theorem pratt_label_GEM_marked_finite_tilt (k : ℕ) (ν : ProbabilityMeasure PrattMarkSpace)
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure PrattMarkSpace) {z | z.1.val≤t}=ENNReal.ofReal t) :
    prattLabelGEMMarkedFiniteLaw k ν =
      (Measure.pi (fun _ : Fin k => (ν : Measure PrattMarkSpace))).withDensity
        (fun x => ENNReal.ofReal (prattLabelMarkedSimplexDensity k (fun i => (x i).1))) := by
  let μ := prattLabelUnitUniformSubtype
  let κ := prattLabelClosedMarkedKernel ν
  let J (z : (Fin k→Icc (0:ℝ) 1)×(Fin k→ℝ)) (i : Fin k) := (z.1 i,z.2 i)
  have hJ : Measurable J := pratt_label_finite_mark_pairing_measurable k
  let d (x : Fin k → PrattMarkSpace) :=
    ENNReal.ofReal (prattLabelMarkedSimplexDensity k (fun i => (x i).1))
  have hd : Measurable d :=
    ((pratt_label_marked_simplex_density_measurable k).comp
      (measurable_pi_iff.mpr (fun i => measurable_fst.comp (measurable_pi_apply i)))).ennreal_ofReal
  unfold prattLabelGEMMarkedFiniteLaw
  rw [pratt_label_clamped_GEM_finite_density k,
    pratt_label_compProd_withDensity_left _ _ _
      (pratt_label_marked_simplex_density_measurable k).ennreal_ofReal]
  change (((Measure.pi (fun _ : Fin k=>μ)).compProd (prattLabelFiniteConditionalKernel κ)).withDensity
    (fun z=>d (J z))).map J = _
  rw [pratt_label_map_withDensity_pullback _ J hJ d hd,
    pratt_label_finite_conditional_product_disintegrates μ κ k]
  rw [show μ.compProd κ = (ν : Measure PrattMarkSpace) from pratt_label_marked_subtype_disintegration ν hCDF]

theorem pratt_label_GEM_marked_finite_support (k : ℕ) (ν : ProbabilityMeasure PrattMarkSpace)
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure PrattMarkSpace) {z | z.1.val≤t}=ENNReal.ofReal t) :
    ∀ᵐ x ∂prattLabelGEMMarkedFiniteLaw k ν, (∀ i,0 < (x i).1.val) ∧ (∑ i,(x i).1.val)<1 := by
  rw [pratt_label_GEM_marked_finite_tilt k ν hCDF]
  have hv (i : Fin k) : Measurable (fun x : Fin k → PrattMarkSpace => (x i).1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply i))
  have hs : MeasurableSet {x : Fin k → PrattMarkSpace | (∀ i,0 < (x i).1.val) ∧ (∑ i,(x i).1.val)<1} := by
    have ho : MeasurableSet {x : Fin k → PrattMarkSpace | ∀ i,0 < (x i).1.val} := by
      rw [show {x : Fin k → PrattMarkSpace | ∀ i,0 < (x i).1.val} = ⋂ i, {x | 0 < (x i).1.val} from by ext x; simp]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (hv i))
    exact ho.inter (measurableSet_lt (Finset.measurable_sum _ (fun i _ => hv i)) measurable_const)
  apply mem_ae_iff.mpr
  rw [withDensity_apply _ hs.compl, ←lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs.compl] with x hx
  have hx' : ¬((∀ i : Fin k, 0 < (x i).1.val) ∧ (∑ i, (x i).1.val)<1) := hx
  rw [prattLabelMarkedSimplexDensity,if_neg hx']
  simp

theorem pratt_label_GEM_marked_finite_integral (k : ℕ) (ν : ProbabilityMeasure PrattMarkSpace)
    (G : (Fin k → PrattMarkSpace) →ᵇ ℝ) :
    (∫ x,G x ∂prattLabelGEMMarkedFiniteLaw k ν)=
      ∫ v, (∫ z,G (fun i=>(v i,z i)) ∂Measure.pi (fun i : Fin k=>prattLabelClosedMarkedKernel ν (v i)))
        ∂prattLabelGEMFiniteMassLaw k := by
  let κ := prattLabelClosedMarkedKernel ν
  let K := prattLabelFiniteConditionalKernel (ι:=Fin k) κ
  let J (z : (Fin k→Icc (0:ℝ) 1)×(Fin k→ℝ)) (i : Fin k) := (z.1 i,z.2 i)
  have hJ : Measurable J := pratt_label_finite_mark_pairing_measurable k
  change (∫ x,G x ∂((prattLabelGEMFiniteMassLaw k).compProd K).map J)=_
  rw [integral_map hJ.aemeasurable G.continuous.measurable.aestronglyMeasurable]
  have hI : Integrable (fun x=>G (J x)) ((prattLabelGEMFiniteMassLaw k).compProd K) :=
    (integrable_const ‖G‖).mono' (G.continuous.measurable.comp hJ).aestronglyMeasurable
      (Eventually.of_forall (fun x=>G.norm_coe_le_norm (J x)))
  rw [Measure.integral_compProd hI]
  rfl

#print axioms pratt_label_GEM_marked_finite_tilt
#print axioms pratt_label_GEM_marked_finite_support
#print axioms pratt_label_GEM_marked_finite_integral
end
end Pratt
