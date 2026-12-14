import Suite.PrattV40QuantitativeShiftedSmallRowNumerics
import Suite.PrattV40QuantitativeGeometricLogStarScale
import Suite.PrattV40QuantitativeLogStarGainRate

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

theorem source_shift_stage_parameters (A₀ : ℝ) (hA₀ : 2≤A₀) :
    ∀ᶠ T : ℝ in atTop,
    let R := Real.log T
    let A := prattStageCap A₀ (sourceLogStar T/10)
    let B := Nat.ceil (10*A)
    let e := 4*Real.log R/R
    let C := (56/5:ℝ)*Real.exp (-e*R)/(R*e)
    0<e ∧ e≤1 ∧ 1≤A ∧ A≤T ∧ (B:ℝ)≤11*R^(1/4:ℝ) ∧ B≤T ∧
      (10:ℝ)*A≤B ∧ 0≤C ∧ C*B≤Real.exp (-10)/100 := by
  let d := Real.exp (-10)/100
  have hd : 0<d := by dsimp [d]; positivity
  let R₀ := max (Real.exp 12) (31/d)
  have hR₀ : 0<R₀ := (Real.exp_pos _).trans_le (le_max_left _ _)
  filter_upwards [source_geometric_stage_below_log_fourth_root A₀ hA₀,
    eventually_ge_atTop (Real.exp R₀)] with T hc ht
  have hT0 := (Real.exp_pos R₀).trans_le ht
  intro R A B e C
  have hR : R₀≤R := (Real.le_log_iff_exp_le hT0).mpr ht
  have hR0 : 0<R := hR₀.trans_le hR
  have hLog : 12≤Real.log R := (Real.le_log_iff_exp_le hR0).mpr ((le_max_left _ _).trans hR)
  have hR1 : 1≤R := by
    have he : (1:ℝ)≤Real.exp 12 := by linarith [Real.add_one_le_exp 12]
    exact he.trans ((le_max_left _ _).trans hR)
  have he0 : 0<e := by dsimp [e]; positivity
  have he1 : e≤1 := by
    apply (div_le_iff₀ hR0).mpr
    have h2 := Real.pow_div_factorial_le_exp (Real.log R) (by linarith : 0≤Real.log R) 2
    norm_num at h2
    rw [Real.exp_log hR0] at h2
    nlinarith [mul_nonneg (show 0≤Real.log R-8 by linarith) (show 0≤Real.log R by linarith)]
  have hA : 1≤A := by
    have H := prattStageCap_growth A₀ (by linarith) (sourceLogStar T/10)
    dsimp [A]
    have hP : (1:ℝ)≤2^(sourceLogStar T/10) := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hP (show 0≤A₀ by linarith)]
  have hB0 : 10*A≤(B:ℝ) := Nat.le_ceil _
  have hBUR : (B:ℝ)≤11*R^(1/4:ℝ) := by
    have hb : (B:ℝ)<10*A+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hPow : R^(1/4:ℝ)≤R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1/4:ℝ)≤1)
  have hBT : (B:ℝ)≤T := by
    have H := Real.pow_div_factorial_le_exp R hR0.le 2
    norm_num at H
    have hE : Real.exp R=T := Real.exp_log hT0
    have hR22 : 22≤R := by
      have hh : (22:ℝ)≤Real.exp 12 := by
        have hh := Real.pow_div_factorial_le_exp 12 (by norm_num) 2
        norm_num at hh
        linarith
      exact hh.trans ((le_max_left _ _).trans hR)
    nlinarith [mul_nonneg hR0.le (sub_nonneg.mpr hR22)]
  have hC0 : 0≤C := by dsimp [C]; positivity
  refine ⟨he0,he1,hA,by linarith, hBUR,hBT,hB0,hC0,?_⟩
  have hB11 : (B:ℝ)≤11*R := hBUR.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
  have hC := source_shifted_exponent_formula R hR0 (by linarith)
  have hC1 : C*B≤(14/5:ℝ)*R^(-4:ℝ)*(11*R) :=
    mul_le_mul hC hB11 (Nat.cast_nonneg _) (by positivity)
  have hPow1 : R^(-4:ℝ)*R≤1/R := by
    rw [Real.rpow_neg hR0.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    rw [inv_mul_eq_div]
    apply (div_le_div_iff₀ (by positivity) hR0).mpr
    simpa [pow_two] using (pow_le_pow_right₀ hR1 (by decide : 2≤4) : R^2≤R^4)
  have h31 : 31/R≤d :=
    (div_le_iff₀ hR0).mpr (by
      have hd0 : (31:ℝ)/d≤R := (le_max_right _ _).trans hR
      exact (div_le_iff₀ hd).mp hd0 |>.trans_eq (mul_comm _ _))
  have H : (14/5:ℝ)*R^(-4:ℝ)*(11*R)≤31/R := calc
    _ = (154/5:ℝ)*(R^(-4:ℝ)*R) := by ring
    _ ≤ (154/5:ℝ)*(1/R) := mul_le_mul_of_nonneg_left hPow1 (by norm_num)
    _ ≤ 31/R := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hR0.le
  exact hC1.trans (H.trans h31)

#print axioms source_shift_stage_parameters
end
end QuantitativePratt
