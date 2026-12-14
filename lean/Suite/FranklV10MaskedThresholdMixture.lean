import Suite.FranklV10MaskedThresholdProcess

namespace FranklV10MaskedThresholdMixture
open Finset FranklV10MaskedThresholdProcess
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- Integrating a finite independent priority law yields independent
Bernoulli inclusions with the mean threshold. There is no condition
on the distribution of a first path coupled to the same thresholds. -/
theorem independent_threshold_mixture (p b : K→ℝ) (v : I→Bool)
    (hp : ∑ k : K,p k=1) :
    (∑ t : I→K,(∏ i : I,p (t i))*(∏ i : I,bernoulliMass (b (t i)) (v i))) =
      ∏ i : I,bernoulliMass (∑ k : K,p k*b k) (v i) := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => p k * bernoulliMass (b k) (v i))]
  apply prod_congr rfl
  intro i _
  cases h : v i
  · change (∑ k : K,p k*(1-b k))=1-(∑ k : K,p k*b k)
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hp]
  · rfl

end
end FranklV10MaskedThresholdMixture
#print axioms FranklV10MaskedThresholdMixture.independent_threshold_mixture
