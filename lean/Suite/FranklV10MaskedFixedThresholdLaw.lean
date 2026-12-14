import Suite.FranklV10MaskedThresholdMarginal
import Suite.FranklV10MaskedSubsetIdentity

namespace FranklV10MaskedFixedThresholdLaw
open Finset FranklV10MaskedConcreteChain FranklV10MaskedInfoDigit FranklV10MaskedSubsetEntropy
open FranklV10MaskedWorld FranklV10MaskedInformation FranklV10MaskedCoarsen
open FranklV10MaskedThresholdProcess FranklV10MaskedThresholdActual FranklV10MaskedThresholdMarginal
noncomputable section
variable {U : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

def historyMask {n : ℕ} (u : History n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => historyDigit n u i=true)

def actualPair (X : Words U) (b : ℕ→ℝ) (n : ℕ) (w : History n×History n) :=
  samplePair (nextForecast X.support X.mass X.bit) b n w.1 w.2

theorem left_history_mask (X : Words U) (n : ℕ) (u : U) :
    historyMask (trace X.bit n u)=selectedMask X n u := by
  ext i
  simp only [historyMask,selectedMask,mem_filter,mem_univ,true_and,historyDigit_trace X.bit u i.isLt]

/-- Actual expected deficit or any other cost depending only on the
first mask can be computed directly in the original word law. -/
theorem joint_first_mask_expectation (X : Words U) (b : ℕ→ℝ) (n : ℕ) (D : Finset (Fin n)→ℝ) :
    (∑ w : History n×History n,actualPair X b n w*D (historyMask w.1))=
      ∑ u∈X.support,X.mass u*D (selectedMask X n u) := by
  rw [Fintype.sum_prod_type]
  have hh := (actual_joint_threshold_laws X.support X.mass X.bit X.nn X.prob b n).1
  simp_rw [actualPair,← sum_mul,hh,←fiber_prefix]
  rw [← sum_fiberwise_of_maps_to
    (show X.support.toSet.MapsTo (trace X.bit n) (Finset.univ : Finset (History n)) by intro _ _; simp)
    (fun u => X.mass u*D (selectedMask X n u))]
  apply sum_congr rfl
  intro a _
  unfold fiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [←left_history_mask,(mem_filter.mp hu).2]

/-- The comparison-mask expectation is exactly the independent
threshold-path expectation, even though the first path is adaptive. -/
theorem joint_second_mask_expectation (X : Words U) (b : ℕ→ℝ) (n : ℕ) (D : Finset (Fin n)→ℝ) :
    (∑ w : History n×History n,actualPair X b n w*D (historyMask w.2))=
      ∑ a : History n,sampleRight b n a*D (historyMask a) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [actualPair,←sum_mul,sample_right_law]

/-- Exact full-history excess inclusion probability, as the local
expected positive excess of the original forecast over the threshold. -/
theorem joint_mask_excess (X : Words U) (b : ℕ→ℝ) (n : ℕ) (i : Fin n) :
    (∑ w : History n×History n,if i∈historyMask w.1\historyMask w.2 then actualPair X b n w else 0) =
      ∑ a : History (i:ℕ),prefixMass X.support X.mass X.bit i a*
        max (nextForecast X.support X.mass X.bit i a-b i) 0 := by
  rw [Fintype.sum_prod_type]
  have he (u v : History n) :
      (if i∈historyMask u\historyMask v then actualPair X b n (u,v) else 0)=
        actualPair X b n (u,v)*excessAt i u v := by
    unfold excessAt
    cases hu : historyDigit n u i <;> cases hv : historyDigit n v i <;> simp [historyMask,hu,hv]
  simp_rw [he,actualPair,terminal_excess_probability _ _ i.isLt,
    real_sampler_reproduces_word X.support X.mass X.bit X.nn X.prob]

end
end FranklV10MaskedFixedThresholdLaw
#print axioms FranklV10MaskedFixedThresholdLaw.joint_first_mask_expectation
#print axioms FranklV10MaskedFixedThresholdLaw.joint_second_mask_expectation
#print axioms FranklV10MaskedFixedThresholdLaw.joint_mask_excess
