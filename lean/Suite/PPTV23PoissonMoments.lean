import Suite.PPTV15PoissonClock
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

def poissonWeight (lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-lam)*lam^n/n.factorial

theorem poissonWeight_nonneg (lam : ℝ) (h : 0≤lam) (n : ℕ) : 0≤poissonWeight lam n := by
  unfold poissonWeight
  positivity

theorem poissonWeight_summable (lam : ℝ) : Summable (poissonWeight lam) := by
  have eq : poissonWeight lam = fun n : ℕ => Real.exp (-lam)*(lam^n/(n.factorial:ℝ)) := by
    funext n
    simp [poissonWeight,mul_div_assoc]
  rw [eq]
  exact (NormedSpace.expSeries_div_summable ℝ lam).mul_left _

theorem poissonWeight_tsum (lam : ℝ) : ∑' n, poissonWeight lam n=1 := by
  simp only [poissonWeight,mul_div_assoc,tsum_mul_left,← real_exp_series,← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem poissonWeight_recurrence (lam : ℝ) (n : ℕ) :
    (n+1:ℕ)*poissonWeight lam (n+1)=lam*poissonWeight lam n := by
  rw [poissonWeight,poissonWeight,Nat.factorial_succ,pow_succ]
  push_cast
  have h : (n:ℝ)+1≠0 := by positivity
  have f : (n.factorial:ℝ)≠0 := by positivity
  field_simp
  ring

theorem poissonWeight_mean (lam : ℝ) :
    Summable (fun n : ℕ => (n:ℝ)*poissonWeight lam n) ∧
    (∑' n : ℕ,(n:ℝ)*poissonWeight lam n)=lam := by
  have s : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*poissonWeight lam (n+1)) := by
    simp_rw [poissonWeight_recurrence]
    exact (poissonWeight_summable lam).mul_left _
  have sm : Summable (fun n : ℕ => (n:ℝ)*poissonWeight lam n) := (summable_nat_add_iff 1).mp s
  refine ⟨sm,?_⟩
  rw [sm.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  simp_rw [poissonWeight_recurrence]
  rw [tsum_mul_left,poissonWeight_tsum,mul_one]

theorem poissonWeight_second_factorial (lam : ℝ) :
    Summable (fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*poissonWeight lam n) ∧
    (∑' n : ℕ,(n:ℝ)*((n:ℝ)-1)*poissonWeight lam n)=lam^2 := by
  have term (n : ℕ) :
      ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1)*poissonWeight lam (n+1)=
        lam*((n:ℝ)*poissonWeight lam n) := by
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    have h := poissonWeight_recurrence lam n
    push_cast at h
    linear_combination (n:ℝ)*h
  have s : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1)*poissonWeight lam (n+1)) := by
    simp_rw [term]
    exact (poissonWeight_mean lam).1.mul_left _
  have sm : Summable (fun n : ℕ => (n:ℝ)*((n:ℝ)-1)*poissonWeight lam n) :=
    (summable_nat_add_iff 1).mp s
  refine ⟨sm,?_⟩
  rw [sm.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  simp_rw [term]
  rw [tsum_mul_left,(poissonWeight_mean lam).2,pow_two]

theorem poissonWeight_variance (lam : ℝ) :
    Summable (fun n : ℕ => ((n:ℝ)-lam)^2*poissonWeight lam n) ∧
    (∑' n : ℕ,((n:ℝ)-lam)^2*poissonWeight lam n)=lam := by
  have eq (n : ℕ) : ((n:ℝ)-lam)^2*poissonWeight lam n =
      (n:ℝ)*((n:ℝ)-1)*poissonWeight lam n+
      (1-2*lam)*((n:ℝ)*poissonWeight lam n)+lam^2*poissonWeight lam n := by ring
  let a := (poissonWeight_second_factorial lam).1
  let b := (poissonWeight_mean lam).1.mul_left (1-2*lam)
  let c := (poissonWeight_summable lam).mul_left (lam^2)
  simp_rw [eq]
  refine ⟨(a.add b).add c,?_⟩
  rw [(a.add b).tsum_add c,a.tsum_add b,tsum_mul_left,tsum_mul_left,
    (poissonWeight_second_factorial lam).2,(poissonWeight_mean lam).2,poissonWeight_tsum]
  ring

#print axioms poissonWeight_mean
#print axioms poissonWeight_variance
end
end LeanSuite.PPTSlot
