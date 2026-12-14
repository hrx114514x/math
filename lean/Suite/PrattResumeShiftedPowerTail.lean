import Suite.PrattResumeEulerShiftProduct

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Elementary telescoping comparison for the shifted Euler majorant. -/
theorem pratt_shifted_power_step (ε x y : ℝ) (hε : 0<ε) (hx : 0<x) (hxy : x≤y) :
    ε*(y-x)*y^(-1-ε) ≤ x^(-ε)-y^(-ε) := by
  have hy : 0<y := hx.trans_le hxy
  have Hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at Hlog
  have hlog : (y-x)/y≤Real.log y-Real.log x := by
    rw [sub_div,div_self hy.ne']
    linarith
  let T := ε*(Real.log y-Real.log x)
  have HT : ε*((y-x)/y)≤Real.exp T-1 := by
    have H := mul_le_mul_of_nonneg_left hlog hε.le
    change ε*((y-x)/y)≤T at H
    linarith [Real.add_one_le_exp T]
  have H := mul_le_mul_of_nonneg_right HT (Real.exp_pos (-ε*Real.log y)).le
  have hEq : Real.exp (-ε*Real.log y)*(Real.exp T-1)= x^(-ε)-y^(-ε) := by
    rw [mul_sub,mul_one,←Real.exp_add,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy]
    have H₁ : -ε*Real.log y+T=Real.log x*(-ε) := by unfold T; ring
    rw [H₁,mul_comm (-ε) (Real.log y)]
  have hPow : y^(-1-ε)=(1/y)*Real.exp (-ε*Real.log y) := by
    rw [Real.rpow_def_of_pos hy,show Real.log y*(-1-ε)=-Real.log y+(-ε*Real.log y) by ring,
      Real.exp_add,Real.exp_neg,Real.exp_log hy,one_div]
  rw [hPow,←hEq, mul_comm (Real.exp (-ε*Real.log y))]
  convert H using 1 <;> ring

theorem pratt_shifted_power_sum (ε : ℝ) (hε : 0<ε) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n+1:ℕ):ℝ)^(-1-ε)) ≤ 1+1/ε := by
  have H (M : ℕ) : ε*(∑ j ∈ Finset.range M, ((j+2:ℕ):ℝ)^(-1-ε)) ≤
      1-((M+1:ℕ):ℝ)^(-ε) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ,mul_add]
        have h := pratt_shifted_power_step ε ((M+1:ℕ):ℝ) ((M+2:ℕ):ℝ) hε
          (by positivity) (by push_cast; linarith)
        have hXY : ((M+2:ℕ):ℝ)-((M+1:ℕ):ℝ)=1 := by push_cast; ring
        rw [hXY,mul_one] at h
        exact (add_le_add ih h).trans_eq (by
          change (1-((M+1:ℕ):ℝ)^(-ε))+(((M+1:ℕ):ℝ)^(-ε)-((M+2:ℕ):ℝ)^(-ε)) = 1-((M+2:ℕ):ℝ)^(-ε)
          ring)
  cases N with
  | zero => simp; positivity
  | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_one,Nat.zero_add,Real.one_rpow,Nat.succ_eq_add_one,Nat.add_assoc]
      have HH := (H M).trans (sub_le_self _ (Real.rpow_nonneg (by positivity) _))
      have HH' := (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using HH)
      linarith

#print axioms pratt_shifted_power_step
#print axioms pratt_shifted_power_sum
end
end Pratt
