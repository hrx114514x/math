import Suite.FranklV10MaskedRealBenchmark

namespace FranklV10MaskedRealBenchmarkCost
open Finset MeasureTheory FranklV10MaskedRealBenchmark FranklV10MaskedThresholdProcess
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace K]

/-- Exact expected value of an arbitrary real cost on the benchmark
mask after drawing independent priorities and averaging the threshold
law. This identifies the actual (5) D(β) term as a real integral. -/
theorem real_integrated_benchmark_cost (μ : Measure K) [IsProbabilityMeasure μ]
    (b : K→ℝ) (hb : Measurable b) (hb₀ : ∀ k,0≤b k) (hb₁ : ∀ k,b k≤1) (C : (I→Bool)→ℝ) :
    (∫ t : I→K,∑ v,probReal b v t*C v ∂(Measure.pi fun _ => μ)) =
      ∑ v,(∏ i : I,bernoulliMass (∫ k,b k ∂μ) (v i))*C v := by
  let μP := Measure.pi (fun _ : I => μ)
  have hp (v : I→Bool) : Integrable (probReal b v) μP :=
    (integrable_const (1:ℝ)).mono' (probReal_measurable b hb v).aestronglyMeasurable
      (ae_of_all μP (fun t => by simpa only [Real.norm_eq_abs,abs_of_nonneg (probReal_unit b hb₀ hb₁ v t).1]
        using (probReal_unit b hb₀ hb₁ v t).2))
  rw [integral_finset_sum _ (fun v _ => (hp v).mul_const (C v))]
  apply sum_congr rfl
  intro v _
  rw [integral_mul_const,real_integrated_benchmark_mask μ b hb hb₀ hb₁]

end
end FranklV10MaskedRealBenchmarkCost
#print axioms FranklV10MaskedRealBenchmarkCost.real_integrated_benchmark_cost
