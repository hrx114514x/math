import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology ENNReal CompactlySupported
noncomputable section
set_option maxHeartbeats 2600000

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def prattLabelProbabilityDualSet : Set (WeakDual ℝ C(X,ℝ)) :=
  (WeakDual.toNormedDual ⁻¹' Metric.closedBall (0 : NormedSpace.Dual ℝ C(X,ℝ)) 1) ∩
    ({L | L (1:C(X,ℝ))=1} ∩ ⋂ f : C(X,ℝ), ⋂ (_ : 0≤f), {L | 0≤L f})

theorem pratt_label_probability_dual_compact :
    IsCompact (prattLabelProbabilityDualSet (X:=X)) := by
  unfold prattLabelProbabilityDualSet
  apply (WeakDual.isCompact_closedBall ℝ (0 : NormedSpace.Dual ℝ C(X,ℝ)) 1).inter_right
  apply IsClosed.inter
  · exact isClosed_eq (WeakDual.eval_continuous _) continuous_const
  · exact isClosed_iInter fun f=>isClosed_iInter fun _=>isClosed_le continuous_const (WeakDual.eval_continuous f)

def prattLabelProbabilityRieszLinear (L : WeakDual ℝ C(X,ℝ)) : C_c(X,ℝ)→ₗ[ℝ]ℝ where
  toFun f := L f.toContinuousMap
  map_add' f g := by
    change L (f.toContinuousMap+g.toContinuousMap)=_
    exact (WeakDual.toNormedDual L).map_add _ _
  map_smul' a f := by
    change L (a • f.toContinuousMap)=a • L f.toContinuousMap
    exact (WeakDual.toNormedDual L).map_smul _ _

theorem pratt_label_probability_dual_positive (L : prattLabelProbabilityDualSet (X:=X))
    (f : C_c(X,ℝ)) (hf : 0≤f) : 0≤prattLabelProbabilityRieszLinear L.val f := by
  have h := L.property.2.2
  exact (mem_iInter.mp (mem_iInter.mp h f.toContinuousMap) hf)

def prattLabelProbabilityRiesz (L : prattLabelProbabilityDualSet (X:=X)) : ProbabilityMeasure X := by
  let μ := RealRMK.rieszMeasure (pratt_label_probability_dual_positive L)
  have hM : μ.real univ=1 := by
    obtain h := RealRMK.integral_rieszMeasure (pratt_label_probability_dual_positive L)
      (⟨(1:C(X,ℝ)), HasCompactSupport.of_compactSpace _⟩)
    change (∫ _ : X,(1:ℝ) ∂μ)=L.val (1:C(X,ℝ)) at h
    rw [integral_const,smul_eq_mul,mul_one,L.property.2.1] at h
    exact h
  have hF : μ univ≠⊤ := by
    intro h
    rw [Measure.real, h, ENNReal.toReal_top] at hM
    norm_num at hM
  have hOne : μ univ=1 := by
    have h := ENNReal.ofReal_toReal hF
    rw [←Measure.real_def,hM,ENNReal.ofReal_one] at h
    exact h.symm
  exact ⟨μ,⟨hOne⟩⟩

theorem pratt_label_probability_riesz_eval (L : prattLabelProbabilityDualSet (X:=X))
    (f : C(X,ℝ)) : (∫ x,f x ∂(prattLabelProbabilityRiesz L : Measure X))=L.val f :=
  RealRMK.integral_rieszMeasure (pratt_label_probability_dual_positive L) (⟨f, HasCompactSupport.of_compactSpace _⟩)

theorem pratt_label_probability_riesz_continuous :
    Continuous (prattLabelProbabilityRiesz (X:=X)) := by
  apply continuous_iff_continuousAt.mpr
  intro L
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have H (J : prattLabelProbabilityDualSet (X:=X)) :
      (∫ x,f x ∂(prattLabelProbabilityRiesz J : Measure X))=J.val f.toContinuousMap :=
    pratt_label_probability_riesz_eval J f.toContinuousMap
  change Tendsto (fun J=>∫ x,f x ∂(prattLabelProbabilityRiesz J : Measure X)) (𝓝 L)
    (𝓝 (∫ x,f x ∂(prattLabelProbabilityRiesz L : Measure X)))
  simp only [H]
  exact ((WeakDual.eval_continuous f.toContinuousMap).comp continuous_subtype_val).continuousAt

def prattLabelProbabilityIntegralDual (μ : ProbabilityMeasure X) : NormedSpace.Dual ℝ C(X,ℝ) := by
  have hi (f : C(X,ℝ)) : Integrable f (μ:Measure X) := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F : C(X,ℝ)→ₗ[ℝ]ℝ :=
    { toFun := fun f=>∫ x,f x ∂(μ:Measure X)
      map_add' := fun f g=>integral_add (hi f) (hi g)
      map_smul' := fun r f=>integral_const_mul r f }
  exact F.mkContinuous 1 (fun f=>by
    have he (x : X) : ‖f x‖≤‖f‖ := ContinuousMap.norm_coe_le_norm _ _
    have H := norm_integral_le_of_norm_le_const (μ:=(μ:Measure X)) (C:=‖f‖) (Eventually.of_forall he)
    simpa [Measure.real] using H)

theorem pratt_label_probability_riesz_surjective :
    Function.Surjective (prattLabelProbabilityRiesz (X:=X)) := by
  intro μ
  let L := prattLabelProbabilityIntegralDual μ
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖∫ x,f x ∂(μ:Measure X)‖≤1*‖f‖
    simpa [Measure.real] using (norm_integral_le_of_norm_le_const (μ:=(μ:Measure X)) (C:=‖f‖)
      (Eventually.of_forall (fun x=>ContinuousMap.norm_coe_le_norm f x)))
  let J : WeakDual ℝ C(X,ℝ) := NormedSpace.Dual.toWeakDual L
  have hJ : J∈prattLabelProbabilityDualSet (X:=X) := by
    refine ⟨?_,?_,?_⟩
    · change L∈Metric.closedBall 0 1
      simpa only [Metric.mem_closedBall,dist_zero_right] using hL
    · change (∫ _ : X,(1:ℝ) ∂(μ:Measure X))=1
      simp
    · apply mem_iInter.mpr
      intro f
      apply mem_iInter.mpr
      intro hf
      exact integral_nonneg (f:=fun x=>f x) (fun x=>by simpa only [ContinuousMap.zero_apply] using hf x)
  refine ⟨⟨J,hJ⟩,?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  simpa only [J,L] using pratt_label_probability_riesz_eval (⟨J,hJ⟩) f.toContinuousMap

theorem pratt_label_probability_measure_compact :
    IsCompact (Set.univ : Set (ProbabilityMeasure X)) := by
  letI : CompactSpace (prattLabelProbabilityDualSet (X:=X)) :=
    isCompact_iff_compactSpace.mp pratt_label_probability_dual_compact
  have h := isCompact_univ.image (pratt_label_probability_riesz_continuous (X:=X))
  rwa [Set.image_univ,pratt_label_probability_riesz_surjective.range_eq] at h

theorem pratt_label_probability_measure_subsequence
    (μ : ℕ→ProbabilityMeasure X) :
    ∃ m : ℕ→ℕ, StrictMono m ∧ ∃ ν : ProbabilityMeasure X,Tendsto (μ∘m) atTop (𝓝 ν) := by
  have H := (pratt_label_probability_measure_compact (X:=X)).isSeqCompact
  obtain ⟨ν,_,m,hm,ht⟩:=H (fun n=>Set.mem_univ (μ n))
  exact ⟨m,hm,ν,ht⟩

#print axioms pratt_label_probability_measure_subsequence
end
end Pratt
