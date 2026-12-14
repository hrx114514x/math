import Suite.PrattResumeEarlyRunLocalRows

namespace Pratt
open Filter Set Classical
open scoped Topology
noncomputable section

/-- Pay for all non-tiny factors on the many branch. The fractional exponent
is fixed and independent of the word length, including words of length one. -/
theorem pratt_early_retained_many_numeric
    (w : ℝ) (j : ℕ) (hw : 1 ≤ w) (hR : 8*Real.log w ≤ w^(1/128000:ℝ)) :
    (8*Real.log w)^j / (w^(1/64:ℝ))^(j/1000+1) ≤
      (w^(-(1/128000:ℝ)))^j := by
  have h0 : 0 < w := zero_lt_one.trans_le hw
  have hR0 : 0 ≤ 8*Real.log w := mul_nonneg (by norm_num) (Real.log_nonneg hw)
  have hE : (j:ℝ) ≤ 1000*((j/1000+1:ℕ):ℝ) := by
    exact_mod_cast (show j ≤ 1000*(j/1000+1) by omega)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR0 hR j) (by positivity)).trans ?_
  have hp (a : ℝ) (n : ℕ) : (w^a)^n = w^(a*(n:ℝ)) := by
    rw [Real.rpow_mul h0.le, Real.rpow_natCast]
  simp only [hp, ← Real.rpow_sub h0]
  apply Real.rpow_le_rpow_of_exponent_le hw
  linarith only [hE]

/-- The few branch has one sieve dimension for every prefix prime, before
summing the reciprocal weights. The first dimension is not charged to the saved
short-step exponent. -/
theorem pratt_early_retained_few_numeric
    (w D : ℝ) (j : ℕ) (hw : 1 ≤ w) (hj : 0<j)
    (hD0 : 0≤D) (hD : D ≤ w^(-(7/8:ℝ)))
    (hR : 8*Real.log w ≤ w^(1/128000:ℝ)) :
    D^(j+1)*((8*Real.log w)^j*(w^2)^(j/1000)) ≤
      w^(-(1:ℝ))*(w^(-(1/128000:ℝ)))^j := by
  have h0 : 0 < w := zero_lt_one.trans_le hw
  have hR0 : 0 ≤ 8*Real.log w := mul_nonneg (by norm_num) (Real.log_nonneg hw)
  have hE : 1000*((j/1000:ℕ):ℝ) ≤ (j:ℝ) := by
    exact_mod_cast (show 1000*(j/1000) ≤ j by omega)
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  refine (mul_le_mul (pow_le_pow_left₀ hD0 hD _) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hR0 hR _) (by positivity)) (by positivity) (by positivity)).trans ?_
  have hp (a : ℝ) (n : ℕ) : (w^a)^n = w^(a*(n:ℝ)) := by
    rw [Real.rpow_mul h0.le, Real.rpow_natCast]
  have htwo : w^2 = w^(2:ℝ) := by simpa using (Real.rpow_natCast w 2).symm
  rw [htwo]
  simp only [hp, ← Real.rpow_add h0]
  apply Real.rpow_le_rpow_of_exponent_le hw
  push_cast
  linarith only [hE,hj']

#print axioms pratt_early_retained_many_numeric
#print axioms pratt_early_retained_few_numeric
end
end Pratt
