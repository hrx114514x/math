import Suite.PPTV23MarkovAlgebra
import Mathlib.Topology.Algebra.InfiniteSum.Module

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {S : Type} [NormedRing S] [NormedAlgebra ℝ S] [CompleteSpace S]

theorem poissonWeight_zero_count (t : ℝ) : poissonWeight t 0=Real.exp (-t) := by simp [poissonWeight]

theorem poissonWeight_tail (t : ℝ) : ∑' n : ℕ,poissonWeight t (n+1)=1-Real.exp (-t) := by
  have e := (poissonWeight_summable t).tsum_eq_zero_add
  rw [poissonWeight_tsum,poissonWeight_zero_count] at e
  linarith

theorem poissonFunctional_idempotent (D : S) (e : D*D=D) (t : ℝ) :
    poissonFunctional D t = Real.exp (-t)•(1:S)+(1-Real.exp (-t))•D := by
  have pow (n : ℕ) : D^(n+1)=D := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,e]
  have s := poissonFunctional_series D t
  rw [← s.tsum_eq,s.summable.tsum_eq_zero_add]
  simp only [pow_zero,poissonWeight_zero_count,pow]
  have tail := (summable_nat_add_iff 1).mpr (poissonWeight_summable t)
  rw [(tail.hasSum.smul_const D).tsum_eq]
  rw [poissonWeight_tail]

theorem poissonFunctional_absorb_right (X D : S) (e : X*D=D) (t : ℝ) :
    poissonFunctional X t * D = D := by
  have pow (n : ℕ) : X^n*D=D := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_assoc,e,ih]
  have h := (poissonFunctional_series X t).mul_right D
  simp only [smul_mul_assoc,pow] at h
  have z := ((poissonWeight_summable t).hasSum.smul_const D).unique h
  rw [poissonWeight_tsum,one_smul] at z
  exact z.symm

theorem poissonFunctional_absorb_left (X D : S) (e : D*X=D) (t : ℝ) :
    D*poissonFunctional X t = D := by
  have pow (n : ℕ) : D*X^n=D := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,e]
  have h := (poissonFunctional_series X t).mul_left D
  simp only [mul_smul_comm,pow] at h
  have z := ((poissonWeight_summable t).hasSum.smul_const D).unique h
  rw [poissonWeight_tsum,one_smul] at z
  exact z.symm

def resetFunctional (X D : S) (l g t : ℝ) : S :=
  Real.exp (-(g*t))•poissonFunctional X (l*t)+(1-Real.exp (-(g*t)))•D

theorem resetFunctional_add (X D : S) (e : D*D=D) (l g s t : ℝ)
    (r : X*D=D) (q : D*X=D) :
    resetFunctional X D l g (s+t)=resetFunctional X D l g s*resetFunctional X D l g t := by
  unfold resetFunctional
  rw [mul_add (a:=g),mul_add (a:=l),neg_add,Real.exp_add,poissonFunctional_add]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,
    poissonFunctional_absorb_right X D r,poissonFunctional_absorb_left X D q,e]
  simp only [smul_add,smul_smul]
  module

#print axioms resetFunctional_add
end
end LeanSuite.PPTSlot
