import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace QuantitativePratt
open Filter
noncomputable section

/-- The same-prime off-diagonal account is small even charging all
target primes without discarding a single coordinate. -/
theorem source_multi_same_prime_sum_small (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∀ (nk K J : ℝ),
      0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      0 ≤ K → K ≤ 2*Real.log n → 0 ≤ J → J ≤ 2*Real.log n →
      C*K*nk*J^2*Real.exp ((-2+4/100)*Real.log n) ≤ 1 := by
  let d := 1/(8*(C+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have h := (isLittleO_log_rpow_atTop (r := (1/10:ℝ)) (by norm_num)).bound hd
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with n hn h
  intro nk K J hnk hLg hK hKb hJ hJb
  have hn0 : 0 < n := by linarith
  have hv : 0 ≤ Real.log n := Real.log_nonneg hn
  have hN := Real.exp_le_exp.mpr hLg
  rw [Real.exp_log hnk] at hN
  rw [Real.norm_of_nonneg hv,Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    Real.rpow_def_of_pos hn0,mul_comm (Real.log n)] at h
  have hpow : (Real.log n)^3 ≤ (d*Real.exp ((1/10)*Real.log n))^3 :=
    pow_le_pow_left₀ hv h _
  have hd1 : d ≤ 1 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hd3 : d^3 ≤ d := by
    exact (pow_le_pow_of_le_one hd.le hd1 (show (1:ℕ) ≤ 3 by decide)).trans_eq (pow_one _)
  have hpow' : (Real.log n)^3 ≤ d*Real.exp ((3/10)*Real.log n) := by
    rw [mul_pow,← Real.exp_nat_mul] at hpow
    have he : (3:ℕ)*((1/10:ℝ)*Real.log n) = (3/10)*Real.log n := by push_cast; ring
    rw [he] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right hd3 (by positivity))
  have hKJ : K*J^2 ≤ 8*(Real.log n)^3 := by
    have hJ2 : J^2 ≤ (2*Real.log n)^2 := pow_le_pow_left₀ hJ hJb _
    exact (mul_le_mul hKb hJ2 (by positivity) (by positivity)).trans_eq (by ring)
  have hCd : 8*C*d ≤ 1 := by
    dsimp [d]
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  calc
    _ = C*(K*J^2)*nk*Real.exp ((-2+4/100)*Real.log n) := by ring
    _ ≤ C*(8*(Real.log n)^3)*Real.exp ((5/4)*Real.log n)*
      Real.exp ((-2+4/100)*Real.log n) := by gcongr
    _ ≤ C*(8*(d*Real.exp ((3/10)*Real.log n)))*Real.exp ((5/4)*Real.log n)*
      Real.exp ((-2+4/100)*Real.log n) := by gcongr
    _ = (8*C*d)*Real.exp ((-41/100)*Real.log n) := by
      rw [show ((-41/100:ℝ)*Real.log n) =
        (3/10)*Real.log n + (5/4)*Real.log n+(-2+4/100)*Real.log n by ring]
      simp only [Real.exp_add]
      ring
    _ ≤ 1*1 := mul_le_mul hCd ((Real.exp_le_one_iff).mpr (by linarith)) (by positivity) (by norm_num)
    _ = 1 := one_mul _

#print axioms source_multi_same_prime_sum_small
end
end QuantitativePratt
