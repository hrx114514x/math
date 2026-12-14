import Suite.FranklScalarTwo
import Mathlib.Tactic

namespace FranklScalarThreeObservation
open Real

theorem pivot_cubic {M c : ℝ} (hM : 1 ≤ M) (hc : 0 ≤ c) (hc' : c ≤ 1/3) :
    (M-c)^2 ≤ M^3 * (1-c)^2 := by
  have hu : 0 ≤ M-1 := by linarith
  have hcoef : 0 ≤ 2-6*c+3*c^2 := by nlinarith [sq_nonneg c]
  have h₀ : 0 ≤ 1-c := by linarith
  have h₁ : 0 ≤ 1-3*c := by linarith
  have he : M^3 * (1-c)^2 - (M-c)^2 =
      (M-1)*((1-c)^2*(M-1)^2 + (2-6*c+3*c^2)*(M-1) + (1-c)*(1-3*c)) := by
    ring
  have hn : 0 ≤ M^3 * (1-c)^2 - (M-c)^2 := by
    rw [he]
    exact mul_nonneg hu (add_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hcoef hu))
      (mul_nonneg h₀ h₁))
  exact sub_nonneg.mp hn

/-- Equation (5) in chains/exact.md §2, the exact exceptional three-term
estimate for the first coefficient at most one third. The proof uses a
nonnegative cubic factorization in place of differentiating the ratio. -/
theorem three_term_observation {M y z c d : ℝ} (hM : 1 ≤ M)
    (hy : 0 < y) (hz : 0 < z) (hyz : z ≤ y)
    (hc : 0 ≤ c) (hc' : c ≤ 1/3) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (htail : max y (z+d*y) ≤ M-c) :
    (log y + log z)/3 - (2/3)*log (1-c) +
      (2/3)*(if d=1 then log 2*d else min (log 2*d) (-log (1-d)/2)) ≤ log M := by
  have hM' : 0 < M := by linarith
  have hM'' : 0 < M-c := by linarith
  have hco : 0 < 1-c := by linarith
  have hh := Real.log_le_log (by positivity : 0 < (M-c)^2) (pivot_cubic hM hc hc')
  rw [Real.log_pow, Real.log_mul (by positivity : M^3 ≠ 0)
    (by positivity : (1-c)^2 ≠ 0), Real.log_pow, Real.log_pow] at hh
  have ht := Real.log_le_log (hy.trans_le (le_max_left _ _)) htail
  have hs := FranklScalarTwo.scalar_two y z d hy hz hyz hd hd'
  push_cast at hh
  linarith

end FranklScalarThreeObservation

#print axioms FranklScalarThreeObservation.three_term_observation
