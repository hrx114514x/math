import Suite.FranklV10MaskedPriorityStatement
import Suite.FranklV10MaskedComparedMask

namespace FranklV10MaskedPriorityDeficit
open Finset Set MeasureTheory FranklV10MaskedConcreteChain FranklV10MaskedWorld
open FranklV10MaskedSubsetEntropy FranklV10MaskedSubsetDeficit FranklV10MaskedSubsetIdentity
open FranklV10MaskedSubsetCoupled FranklV10MaskedFixedThresholdLaw FranklV10MaskedFixedThresholdBound
open FranklV10MaskedOrderedBenchmark FranklV10MaskedOrderInvariance FranklV10MaskedOrderedThreshold
open FranklV10MaskedPriorityMeasurable FranklV10MaskedPriorityTheorem FranklV10MaskedPrioritySort
open FranklV10MaskedRealBenchmarkCost FranklV10MaskedUniformThreshold FranklV10MaskedThresholdProbability
noncomputable section
variable {U V : Type*}

local instance orderMeasurableSpace (n : ℕ) : MeasurableSpace (Fin n≃Fin n) := ⊤

theorem perm_expected_mask_deficit (X : Words U) (Y : Words V) {n : ℕ} (e : Fin n≃Fin n) :
    expectedMaskDeficit (permWords X e) (permWords Y e) n=expectedMaskDeficit X Y n := by
  have hm (u : U) : (selectedMask (permWords X e) n u).image e=selectedMask X n u := by
    ext j
    simp only [selectedMask,permWords,permBits_fin,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,he⟩
      rwa [he] at hi
    · intro hj
      exact ⟨e.symm j,by simpa using hj,e.apply_symm_apply j⟩
  unfold expectedMaskDeficit
  apply sum_congr rfl
  intro u _
  change X.mass u*subsetTotalCorrelation Y.support Y.mass
    (fun (v : V) (i : Fin n) => permBits e Y.bit v i) (selectedMask (permWords X e) n u)=_
  rw [subsetCorrelation_perm Y e,hm]

theorem fixed_threshold_deficit_compare (X : Words U) (Y : Words V) (n : ℕ)
    (b₀ : ℕ→ℝ) (hb₀ : ∀ i,b₀ i∈Icc (0:ℝ) 1) :
    expectedMaskDeficit X Y n≤comparisonDeficit Y b₀ n+comparisonCost X Y b₀ n := by
  let D := subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
  have h₀ (w : History n×History n) : 0≤actualPair X b₀ n w :=
    (actual_joint_is_probability X.support X.mass X.bit X.nn X.prob b₀ hb₀ n).1 w.1 w.2
  have h₁ := joint_first_mask_expectation X b₀ n D
  have hh := coupled_mask_subset_deficit Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
    Y.nn Y.prob Finset.univ (actualPair X b₀ n) (fun w _ => h₀ w)
    (fun w => historyMask w.1) (fun w => historyMask w.2)
  dsimp only at hh
  change (∑ w : History n×History n,actualPair X b₀ n w*D (historyMask w.1))≤
    (∑ w : History n×History n,actualPair X b₀ n w*D (historyMask w.2))+_ at hh
  rw [h₁,joint_second_mask_expectation X b₀ n D] at hh
  simp_rw [joint_mask_excess X b₀ n] at hh
  exact hh

/-- Exact continuously prioritized improved deficit bound (9), with
site cost equal to its information with all the other sites. -/
theorem priority_mask_deficit_bound (X : Words U) (Y : Words V) (n : ℕ) (b₀ : ℝ→ℝ)
    (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) (hb₁ : ∀ k,b₀ k≤1) :
    let μP := Measure.pi (fun _ : Fin n => unitUniform)
    let β := ∫ k,b₀ k ∂unitUniform
    expectedMaskDeficit X Y n≤benchmarkDeficit Y (fun _ : Fin n => β)+
      (∫ u,priorityC X Y priorityOrder b₀ u ∂μP) := by
  dsimp only
  let μP := Measure.pi (fun _ : Fin n => unitUniform)
  let D := fun u : Fin n→ℝ => benchmarkDeficit Y (fun i => b₀ (u i))
  let C := priorityC X Y (priorityOrder (n := n)) b₀
  have hD : Integrable D μP := benchmarkDeficit_integrable unitUniform Y n b₀ hM hb₀ hb₁
  have hC : Integrable C μP := measurable_order_cost_integrable unitUniform X Y priorityOrder
    priorityOrder_measurable b₀ hM hb₀
  have hlocal (u : Fin n→ℝ) : expectedMaskDeficit X Y n≤D u+C u := by
    let e := priorityOrder u
    let B := thresholdSchedule e (fun i => b₀ (u i))
    have hB (j : ℕ) : B j∈Icc (0:ℝ) 1 := by
      by_cases hj : j<n
      · unfold B thresholdSchedule
        rw [dif_pos hj]
        exact ⟨hb₀ _,hb₁ _⟩
      · unfold B thresholdSchedule
        rw [dif_neg hj]
        exact ⟨le_rfl,zero_le_one⟩
    have hh := fixed_threshold_deficit_compare (permWords X e) (permWords Y e) n B hB
    unfold B at hh
    rw [perm_expected_mask_deficit,comparison_deficit_ordered] at hh
    exact hh
  have hh := integral_mono (integrable_const (expectedMaskDeficit X Y n)) (hD.add hC) hlocal
  have hsum : (∫ u,D u+C u ∂μP)=(∫ u,D u ∂μP)+(∫ u,C u ∂μP) := integral_add hD hC
  change (∫ _ : Fin n→ℝ,expectedMaskDeficit X Y n ∂μP)≤∫ u,D u+C u ∂μP at hh
  rw [integral_const,hsum] at hh
  simp only [measureReal_univ_eq_one,one_smul] at hh
  have he : (∫ u,D u ∂μP)=benchmarkDeficit Y (fun _ : Fin n => ∫ k,b₀ k ∂unitUniform) :=
    real_integrated_benchmark_cost unitUniform b₀ hM hb₀ hb₁ _
  rw [he] at hh
  exact hh

end
end FranklV10MaskedPriorityDeficit
#print axioms FranklV10MaskedPriorityDeficit.priority_mask_deficit_bound
