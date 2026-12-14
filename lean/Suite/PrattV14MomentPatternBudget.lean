import Suite.PrattV14MomentExponentAbsorption
import Suite.PrattV14PrimeReciprocalCutoff

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

theorem pratt_log_two_lower : (1/2:ℝ)≤Real.log 2 := by
  have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(1/2:ℝ) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at H
  linarith

/-- The source crossing count is at most 6w even when capped by the
    actual log z ≤ v w² bound. -/
theorem pratt_crossing_le_six_w (z U v : ℝ) (P : ℕ) (hU : 0<U) (hVU : U≤v)
    (hCross : (2:ℝ)^P≤Real.log z/U)
    (hLog : Real.log z≤v*(1+Real.log (v/U))^2) :
    (P:ℝ)≤6*(1+Real.log (v/U)) := by
  let x := v/U
  let w := 1+Real.log x
  have hx : 1≤x := (le_div_iff₀ hU).mpr (by simpa using hVU)
  have hex : 0<x := by linarith
  have hw : 1≤w := by dsimp [w]; linarith [Real.log_nonneg hx]
  have hw0 : 0<w := by linarith
  have hLog' : Real.log z/U≤x*w^2 := by
    change Real.log z≤v*w^2 at hLog
    exact (div_le_div_of_nonneg_right hLog hU.le).trans_eq (by unfold x; ring)
  have H := Real.log_le_log (show (0:ℝ)<(2:ℝ)^P by positivity) (hCross.trans hLog')
  rw [Real.log_pow,Real.log_mul hex.ne' (pow_ne_zero _ hw0.ne'),Real.log_pow] at H
  have H0 : Real.log x≤w := by dsimp [w]; linarith
  have H1 : Real.log w≤w := by linarith [Real.log_le_sub_one_of_pos hw0]
  have H2 := mul_le_mul_of_nonneg_left pratt_log_two_lower (show (0:ℝ)≤P by positivity)
  change (P:ℝ)≤6*w
  norm_num at H
  linarith

theorem pratt_crossing_large_count_budget (C P : ℕ) (w : ℝ) (hw : 1≤w)
    (hP : (P:ℝ)≤6*w) :
    ((2*(C+P)*(P+1):ℕ):ℝ)≤(14*((C:ℝ)+6))*w^2 := by
  have h1 : (C:ℝ)+P≤((C:ℝ)+6)*w := by
    nlinarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ)≤C by positivity)]
  have h2 : (P:ℝ)+1≤7*w := by linarith
  have H := mul_le_mul h1 h2 (show 0≤(P:ℝ)+1 by positivity) (by positivity)
  push_cast
  nlinarith

/-- Once the three elementary record budgets are known, their exact
    product contributes only exp(O(k U w²)), including the padded
    sorted-list pattern factor and the prime-reciprocal factor. -/
theorem pratt_pattern_sum_of_exp_budgets (t K H : ℕ) (U w S : ℝ)
    (hU : 0≤U) (hw : 1≤w) (hS : 0≤S) (A₁ A₂ A₃ A₄ : ℝ)
    (hA₁ : 0≤A₁) (hA₂ : 0≤A₂) (hA₃ : 0≤A₃) (hA₄ : 0≤A₄)
    (hH : ((H+1:ℕ):ℝ)≤Real.exp (A₁*U*w))
    (hK : (K:ℝ)≤A₂*w^2) (hT : ((t*K:ℕ):ℝ)≤Real.exp (A₃*U))
    (hP : 2+S≤Real.exp (A₄*U)) :
    ((H+1:ℕ):ℝ)^t*((t*K:ℕ):ℝ)^(t*K)*(2+S)^(t*K) ≤
      Real.exp (((t:ℝ)*(A₁+A₂*(A₃+A₄)))*U*w^2) := by
  have H1 := pow_le_pow_left₀ (show (0:ℝ)≤((H+1:ℕ):ℝ) by positivity) hH t
  have H2 := pow_le_pow_left₀ (show (0:ℝ)≤((t*K:ℕ):ℝ) by positivity) hT (t*K)
  have H3 := pow_le_pow_left₀ (show 0≤2+S by linarith) hP (t*K)
  have H4 := mul_le_mul (mul_le_mul H1 H2 (by positivity) (by positivity)) H3 (by positivity) (by positivity)
  refine H4.trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hw' : w≤w^2 := by nlinarith
  have HH1 := mul_le_mul_of_nonneg_left hw' (show 0≤(t:ℝ)*A₁*U by positivity)
  have HH2 := mul_le_mul_of_nonneg_left hK (show 0≤(t:ℝ)*(A₃+A₄)*U by positivity)
  push_cast
  nlinarith

#print axioms pratt_crossing_le_six_w
#print axioms pratt_crossing_large_count_budget
#print axioms pratt_pattern_sum_of_exp_budgets
end
end Pratt
