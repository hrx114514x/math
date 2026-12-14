import Suite.PrattResumeBinaryGEMAlgebra
namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

theorem pratt_gem_binary_children_infinite (U W Z : ℕ→ℝ)
    (hU : ∀ n,U n∈Ioo (0:ℝ) 1)
    (hZ : ∀ n,Z n=prattBinaryToll (U n)+U n*W n+(1-U n)*Z (n+1))
    (hR : Tendsto (prattLabelStickResidual U) atTop (𝓝 0))
    (hTail : Tendsto (fun n=>prattLabelStickResidual U n*Z n) atTop (𝓝 0))
    (hT : Summable (fun n=>prattLabelStickResidual U n*prattBinaryToll (U n)))
    (hW : Summable (fun n=>prattLabelStickWeight U n*W n)) :
    Summable (fun n=>binaryTollLog (prattLabelStickWeight U n)) ∧
      Z 0=1+(∑' n,binaryTollLog (prattLabelStickWeight U n))+
        (∑' n,prattLabelStickWeight U n*W n) := by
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
    simpa only [sub_zero] using (hT.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds.sub hR)).sub hL
  have hneg (i : ℕ) : binaryTollLog (prattLabelStickWeight U i) ≤ 0 := by
    have h := (pratt_label_stick_finite_mass U hU i).2.1
    exact mul_nonpos_of_nonneg_of_nonpos h.1.le (Real.log_nonpos h.1.le h.2.le)
  have hs : Summable (fun n=>binaryTollLog (prattLabelStickWeight U n)) := by
    have hv : Tendsto (fun n=>∑ k∈Finset.range n,-binaryTollLog (prattLabelStickWeight U k))
      atTop (𝓝 (-(Q-1))) := by simpa only [Finset.sum_neg_distrib] using hS.neg
    have hv' := summable_of_sum_range_le (fun n=>neg_nonneg.mpr (hneg n))
      (fun j=>ge_of_tendsto hv (Filter.eventually_atTop.2 ⟨j,fun k h=>Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono h) (fun i _ _=>neg_nonneg.mpr (hneg i))⟩))
    simpa only [neg_neg] using hv'.neg
  refine ⟨hs,?_⟩
  have hconst : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hF := (((hconst.sub hR).add hs.hasSum.tendsto_sum_nat).add hL).add
    hW.hasSum.tendsto_sum_nat |>.add hTail
  have hA (n : ℕ) := pratt_gem_binary_children_finite_remainder U W Z hU hZ n
  have hRHS : Tendsto (fun _ : ℕ=>Z 0) atTop
      (𝓝 (1+(∑' n,binaryTollLog (prattLabelStickWeight U n))+(∑' n,prattLabelStickWeight U n*W n))) := by
    simp only [sub_zero,add_zero] at hF
    convert hF using 1
    exact funext hA
  exact tendsto_nhds_unique tendsto_const_nhds hRHS

#print axioms pratt_gem_binary_children_infinite
end
end Pratt
