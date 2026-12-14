import Suite.PPTV23PoissonMoments
import Mathlib.Analysis.Normed.Algebra.Exponential

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {S : Type} [NormedRing S] [NormedAlgebra ℝ S] [CompleteSpace S]

def poissonFunctional (X : S) (t : ℝ) : S :=
  Real.exp (-t) • NormedSpace.exp ℝ (t•X)

theorem commute_same_smul (X : S) (s t : ℝ) : Commute (s•X) (t•X) := by
  unfold Commute SemiconjBy
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm s t]

theorem poissonFunctional_add (X : S) (s t : ℝ) :
    poissonFunctional X (s+t)=poissonFunctional X s * poissonFunctional X t := by
  unfold poissonFunctional
  rw [neg_add,Real.exp_add,add_smul,NormedSpace.exp_add_of_commute (commute_same_smul X s t)]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (Real.exp (-s)) (Real.exp (-t))]

theorem poissonFunctional_series (X : S) (t : ℝ) :
    HasSum (fun n : ℕ => poissonWeight t n • X^n) (poissonFunctional X t) := by
  unfold poissonFunctional
  have F := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (t•X)).const_smul (Real.exp (-t))
  convert F using 1
  ext n
  simp [poissonWeight,smul_pow,smul_smul,div_eq_mul_inv]
  congr 1
  ring

theorem poissonFunctional_zero (X : S) : poissonFunctional X 0=1 := by simp [poissonFunctional]

#print axioms poissonFunctional_add
#print axioms poissonFunctional_series
end
end LeanSuite.PPTSlot
