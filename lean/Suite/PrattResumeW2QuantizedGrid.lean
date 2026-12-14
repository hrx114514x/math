import Suite.PrattResumeW2Quantizer
import Suite.PrattResumeWeakMomentTail
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section

def prattQuantizerWeights {I : Type*} (μ : Measure ℝ) (t : ℝ→I) (i : I) : ℝ :=
  (μ (t ⁻¹' {i})).toReal

theorem pratt_quantizer_weights_sum {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ→I) (ht : Measurable t) :
    ∑ i,prattQuantizerWeights μ t i=1 := by
  have S := congrArg (fun m : Measure I => m univ) (Measure.map_eq_sum μ t ht)
  simp only [Measure.map_apply ht MeasurableSet.univ, preimage_univ, measure_univ,
    Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,tsum_fintype] at S
  unfold prattQuantizerWeights
  rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top μ _),←S,ENNReal.toReal_one]

theorem pratt_quantizer_map_as_mesh {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ→I) (ht : Measurable t) (z : I→ℝ) :
    μ.map (z∘t)=prattMeshAtomLaw (prattQuantizerWeights μ t) z := by
  have hz : Measurable z := measurable_of_countable z
  rw [←Measure.map_map hz ht,Measure.map_eq_sum μ t ht,Measure.map_sum hz.aemeasurable,Measure.sum_fintype]
  unfold prattMeshAtomLaw prattLabelFiniteAtomicMeasure prattQuantizerWeights
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_smul,Measure.map_dirac hz, ENNReal.ofReal_toReal (measure_ne_top μ _)]

theorem pratt_mesh_weight_variation_tendsto {I ι : Type*} [Fintype I] {l : Filter ι}
    (μ : ι→ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) (t : ℝ→I)
    (h : Tendsto μ l (𝓝 ν))
    (null : ∀ i,(ν:Measure ℝ) (frontier (t ⁻¹' {i}))=0) :
    Tendsto (fun n=>∑ i,|prattQuantizerWeights (μ n:Measure ℝ) t i-
                             prattQuantizerWeights (ν:Measure ℝ) t i|) l (𝓝 0) := by
  have H (i : I) : Tendsto (fun n=>prattQuantizerWeights (μ n:Measure ℝ) t i) l
      (𝓝 (prattQuantizerWeights (ν:Measure ℝ) t i)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (null i))
  have C (i : I) := ((H i).sub (tendsto_const_nhds (x:=prattQuantizerWeights (ν:Measure ℝ) t i))).abs
  simpa only [sub_self,abs_zero,Finset.sum_const_zero] using tendsto_finset_sum Finset.univ
    (fun i _=> C i)

/-- Transport via a common finite quantizer, with explicit cost of
the two deterministic couplings and ordinary finite total variation. -/
theorem pratt_W₂_le_quantized_grid {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ→I) (ht : Measurable t) (z : I→ℝ) (R δ : ℝ) (hR : 0<R) (hδ : 0≤δ)
    (range : ∀ i,|z i|≤R) (mesh : ∀ x,|x|≤R → |x-z (t x)|≤δ)
    (hμ : Integrable (fun x : ℝ=>x^2) μ) (hν : Integrable (fun x : ℝ=>x^2) ν) :
    prattSquaredW₂ μ ν ≤
      2*(δ^2+4*(∫ x in {x : ℝ | R < |x|},x^2 ∂μ)) +
      4*((2*R)^2*(∑ i,|prattQuantizerWeights μ t i-prattQuantizerWeights ν t i|)/2 +
         (δ^2+4*(∫ x in {x : ℝ | R < |x|},x^2 ∂ν))) := by
  let q := z∘t
  have M : Measurable q := (measurable_of_countable z).comp ht
  let A := μ.map q
  let B := ν.map q
  letI : IsProbabilityMeasure A := isProbabilityMeasure_map M.aemeasurable
  letI : IsProbabilityMeasure B := isProbabilityMeasure_map M.aemeasurable
  have hA : Integrable (fun x : ℝ=>x^2) A := by
    apply (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable M.aemeasurable).2
    refine (integrable_const (R^2)).mono' ((M.pow_const 2).aestronglyMeasurable) ?_
    exact Eventually.of_forall (fun x=>by
      change ‖(q x)^2‖≤R^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (q x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (range (t x)) _)
  obtain ⟨Iμ,Cμ⟩ := pratt_quantizer_squared_error μ q M R δ hδ (fun x=>range (t x)) mesh hμ
  obtain ⟨Iν,Cν⟩ := pratt_quantizer_squared_error ν q M R δ hδ (fun x=>range (t x)) mesh hν
  have mμ := (pratt_deterministic_quadratic_cost μ q M Iμ).1
  have mν := (pratt_deterministic_quadratic_cost ν q M Iν).2
  have pμ : prattSquaredW₂ μ A≤_ := (csInf_le (pratt_costs_bddBelow _ _) mμ).trans Cμ
  have pν : prattSquaredW₂ B ν≤_ := (csInf_le (pratt_costs_bddBelow _ _) mν).trans Cν
  have F := pratt_W₂_finite_common_mesh (prattQuantizerWeights μ t)
    (prattQuantizerWeights ν t) z R (fun i=>ENNReal.toReal_nonneg)
    (fun i=>ENNReal.toReal_nonneg) (pratt_quantizer_weights_sum μ t ht)
    (pratt_quantizer_weights_sum ν t ht) (fun i=>abs_le.mp (range i))
  rw [←pratt_quantizer_map_as_mesh μ t ht z,←pratt_quantizer_map_as_mesh ν t ht z] at F
  have I : (prattQuadraticCouplingCosts A ν).Nonempty := pratt_quadratic_cost_exists A ν hA hν
  have T := pratt_squared_W₂_le_two_add μ A ν ⟨_,mμ⟩ I
  have U := pratt_squared_W₂_le_two_add A B ν F.1 ⟨_,mν⟩
  linarith only [T,U,pμ,pν,F.2]

end
end Pratt

#print axioms Pratt.pratt_quantizer_map_as_mesh
#print axioms Pratt.pratt_mesh_weight_variation_tendsto
#print axioms Pratt.pratt_W₂_le_quantized_grid
