import Suite.PrattResumeBinaryActualGEM
import Suite.PrattResumeLabelDepthGEMPrefixExpectation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Pratt
open MeasureTheory Set Filter
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section

theorem pratt_gem_entropy_summable_actual :
    ∀ᵐ U ∂prattWalkUniformProduct,
      Summable (fun n=>binaryTollLog (prattLabelStickWeight U n)) := by
  filter_upwards [pratt_walk_uniform_ae,pratt_gem_spine_toll_abs_summable] with U hU hT
  have hR := hT.2
  have hL : Tendsto (fun n=>binaryTollLog (prattLabelStickResidual U n)) atTop (𝓝 0) := by
    simpa [binaryTollLog] using binaryTollLog_continuous.continuousAt.tendsto.comp hR
  let Q := ∑' n,prattLabelStickResidual U n*prattBinaryToll (U n)
  have hE (n : ℕ) :
      (∑ k∈Finset.range n,binaryTollLog (prattLabelStickWeight U k))=
        (∑ k∈Finset.range n,prattLabelStickResidual U k*prattBinaryToll (U k))-
          (1-prattLabelStickResidual U n)-binaryTollLog (prattLabelStickResidual U n) := by
    linarith [pratt_gem_entropy_weighted_binary_toll_finite U hU n]
  have hS : Tendsto (fun n=>∑ k∈Finset.range n,binaryTollLog (prattLabelStickWeight U k))
      atTop (𝓝 (Q-1)) := by
    simp only [hE]
    simpa only [sub_zero] using (hT.1.of_norm.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds.sub hR)).sub hL
  have hneg (i : ℕ) : binaryTollLog (prattLabelStickWeight U i)≤0 := by
    have h := (pratt_label_stick_finite_mass U hU i).2.1
    exact mul_nonpos_of_nonneg_of_nonpos h.1.le (Real.log_nonpos h.1.le h.2.le)
  have hv : Tendsto (fun n=>∑ k∈Finset.range n,-binaryTollLog (prattLabelStickWeight U k))
      atTop (𝓝 (-(Q-1))) := by simpa only [Finset.sum_neg_distrib] using hS.neg
  have hv' := summable_of_sum_range_le (fun n=>neg_nonneg.mpr (hneg n))
    (fun j=>ge_of_tendsto hv (Filter.eventually_atTop.2 ⟨j,fun k h=>Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun i _ _=>neg_nonneg.mpr (hneg i))⟩))
  simpa only [neg_neg] using hv'.neg

/-- The exact original GEM scalar update restricted to the first n
weights in both terms. No renormalization of the last retained mark. -/
def prattGEMValuePrefix (n : ℕ) (x : (ℕ→ℝ)×(ℕ→ℝ)) : ℝ :=
  1+(∑ i∈Finset.range n,binaryTollLog (prattLabelStickWeight x.1 i))+
    (∑ i∈Finset.range n,prattLabelStickWeight x.1 i*x.2 i)

theorem pratt_GEM_value_prefix_measurable (n : ℕ) : Measurable (prattGEMValuePrefix n) := by
  unfold prattGEMValuePrefix
  have E (i : ℕ) : Measurable (fun x : (ℕ→ℝ)×(ℕ→ℝ)=>binaryTollLog (prattLabelStickWeight x.1 i)) :=
    binaryTollLog_continuous.measurable.comp ((pratt_label_stick_weight_measurable i).comp measurable_fst)
  have V (i : ℕ) : Measurable (fun x : (ℕ→ℝ)×(ℕ→ℝ)=>prattLabelStickWeight x.1 i*x.2 i) :=
    ((pratt_label_stick_weight_measurable i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_const.add ((Finset.range n).measurable_sum (fun i _=>E i))).add
    ((Finset.range n).measurable_sum (fun i _=>V i))

theorem pratt_GEM_actual_prefix_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hI : Integrable id ν) :
    ∀ᵐ x ∂prattGEMMarkedProduct ν,
      Tendsto (fun n=>prattGEMValuePrefix n x) atTop (𝓝 (prattGEMValue x)) := by
  have P : MeasurePreserving (Prod.fst : (ℕ→ℝ)×(ℕ→ℝ)→(ℕ→ℝ))
      (prattGEMMarkedProduct ν) prattWalkUniformProduct :=
    ⟨measurable_fst,by simp [prattGEMMarkedProduct]⟩
  filter_upwards [P.quasiMeasurePreserving.ae pratt_gem_entropy_summable_actual,
    pratt_gem_weighted_marks_abs_summable ν hI] with x E M
  have c : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact (c.add E.hasSum.tendsto_sum_nat).add M.of_norm.hasSum.tendsto_sum_nat

/-- Genuine expectation of the actual finite GEM prefix converges to
the test expectation under the actual fixed law. -/
theorem pratt_GEM_actual_fixed_law_prefix_test (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hI : Integrable id ν) (fix : (prattGEMMarkedProduct ν).map prattGEMValue=ν)
    (F : ℝ→ᵇℝ) :
    Tendsto (fun n=>∫ x,F (prattGEMValuePrefix n x) ∂prattGEMMarkedProduct ν) atTop (𝓝 (∫ x,F x ∂ν)) := by
  letI : IsProbabilityMeasure (prattGEMMarkedProduct ν) := by
    unfold prattGEMMarkedProduct
    infer_instance
  have H : Tendsto (fun n=>∫ x,F (prattGEMValuePrefix n x) ∂prattGEMMarkedProduct ν) atTop
      (𝓝 (∫ x,F (prattGEMValue x) ∂prattGEMMarkedProduct ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>‖F‖)
    · intro n
      exact (F.continuous.measurable.comp (pratt_GEM_value_prefix_measurable n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n=>Eventually.of_forall fun x=>F.norm_coe_le_norm (prattGEMValuePrefix n x)
    · filter_upwards [pratt_GEM_actual_prefix_tendsto ν hI] with x hx
      exact (F.continuous.tendsto _).comp hx
  rwa [←integral_map prattGEMValue_measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable,fix] at H

end
end Pratt

#print axioms Pratt.pratt_GEM_actual_fixed_law_prefix_test
