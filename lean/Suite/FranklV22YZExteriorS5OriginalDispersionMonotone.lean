import Suite.FranklV22YZExteriorS5ActualOrientationFloorsIntegrated

namespace FranklV22YZExteriorS5ActualOrientationMix
open Real Set

/-- The three actual dispersion numerators in S5 increase in the bounded
original rate. Zero base mass is treated with the same real-division
convention as the verified original weights. -/
theorem original_orientation_floor_monotone {k p x y : ℝ}
    (K : 0≤k) (P : 0≤p) (X : 0≤x) (XY : x≤y) :
    (x^2/(k+2*x))^2≤(y^2/(k+2*y))^2 ∧
    (x^3/(k+2*x)^2)^2≤(y^3/(k+2*y)^2)^2 ∧
    (x^3/(p*(k+2*x)))^2≤(y^3/(p*(k+2*y)))^2 := by
  have Y := X.trans XY
  have U0 : 0≤k+2*x := by positivity
  have V0 : 0≤k+2*y := by positivity
  have R : x/(k+2*x)≤y/(k+2*y) := by
    rcases eq_or_lt_of_le X with E | E
    · simp [←E,div_nonneg Y V0]
    · have U : 0<k+2*x := by linarith only [K,E]
      have V : 0<k+2*y := by linarith only [K,E,XY]
      apply (div_le_div_iff₀ U V).2
      have H := mul_nonneg K (sub_nonneg.mpr XY)
      nlinarith only [H]
  have R0 : 0≤x/(k+2*x) := div_nonneg X U0
  have S2 : x^2/(k+2*x)≤y^2/(k+2*y) := by
    simp only [pow_two,mul_div_assoc]
    exact mul_le_mul XY R R0 Y
  have S31 : x^3/(k+2*x)^2≤y^3/(k+2*y)^2 := by
    have E (a : ℝ) : a^3/(k+2*a)^2=a*(a/(k+2*a))^2 := by
      rw [div_pow,←mul_div_assoc]
      ring
    rw [E,E]
    exact mul_le_mul XY (pow_le_pow_left₀ R0 R 2) (sq_nonneg _) Y
  have S32 : x^3/(p*(k+2*x))≤y^3/(p*(k+2*y)) := by
    have E (a : ℝ) : a^3/(p*(k+2*a))=(a^2/p)*(a/(k+2*a)) := by
      rw [div_mul_div_comm]
      ring
    rw [E,E]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ X XY 2) P) R R0 (div_nonneg (sq_nonneg _) P)
  exact ⟨pow_le_pow_left₀ (div_nonneg (sq_nonneg _) U0) S2 2,
    pow_le_pow_left₀ (div_nonneg (pow_nonneg X 3) (sq_nonneg _)) S31 2,
    pow_le_pow_left₀ (div_nonneg (pow_nonneg X 3) (mul_nonneg P U0)) S32 2⟩

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.original_orientation_floor_monotone
