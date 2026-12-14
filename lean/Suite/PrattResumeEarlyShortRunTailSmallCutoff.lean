import Suite.PrattResumeEarlyShortRun

namespace Pratt
noncomputable section
set_option maxHeartbeats 2600000

/-- Quantitative deterministic reduction used to throw away excessively
long terminal short runs. No estimate on how many such runs occur. -/
theorem pratt_early_short_run_long_tail_small_cutoff {r p j : ℕ} (h : PrattEarlyShortRun r p j)
    (w C : ℝ) (hw : 0≤w) (hC : 0≤C)
    (hr : Real.log r≤C*(1+w)^((4:ℝ)/3))
    (hj : w^((1:ℝ)/32)≤j) :
    Real.log p≤(32*C+8)*(1+(j:ℝ))^44 := by
  have hlogR0 : 0≤Real.log r := by
    cases h with
    | empty => exact Real.log_natCast_nonneg _
    | step hh _ => exact Real.log_nonneg (by exact_mod_cast hh.1.one_lt.le)
  have hlogP0 : 0≤Real.log p := Real.log_natCast_nonneg _
  let a := (Real.log r)^((1:ℝ)/4)
  let b : ℝ := j
  let v := 1+b
  have ha0 : 0≤a := Real.rpow_nonneg hlogR0 _
  have hb0 : 0≤b := by positivity
  have hv1 : 1≤v := by unfold v; linarith
  have hv0 : 0≤v := by linarith
  have h4 (u : ℝ) (hu : 0≤u) : (u^((1:ℝ)/4))^4=u := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hu]
    norm_num
  have hquarter := pratt_early_short_run_quarter h
  have hP4 : Real.log p≤(a+b)^4 := by
    rw [← h4 _ hlogP0]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hlogP0 _) hquarter _
  have hAB : (a+b)^4≤8*(a^4+b^4) := by
    have H : (a+b)^2≤2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
    have H' := pow_le_pow_left₀ (sq_nonneg (a+b)) H 2
    nlinarith [sq_nonneg (a^2-b^2)]
  have hW : w≤b^32 := by
    have h32 : (w^(1/32:ℝ))^32 = w := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hw]
      norm_num
    rw [←h32]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hw _) hj _
  have hV4 : b^4≤v^4 := pow_le_pow_left₀ hb0 (by unfold v; linarith) _
  have hV46 : v^4≤v^44 := pow_le_pow_right₀ hv1 (by decide)
  have hW' : 1+w≤2*v^32 := by
    have hh : 1≤v^32 := one_le_pow₀ hv1
    have h32 : b^32≤v^32 := pow_le_pow_left₀ hb0 (by unfold v; linarith) _
    linarith only [hW,h32,hh]
  have hRpow : (1+w)^((4:ℝ)/3)≤4*v^44 := by
    have A := Real.rpow_le_rpow (show 0≤1+w by linarith) hW' (by norm_num : (0:ℝ)≤4/3)
    have h2 : (2:ℝ)^((4:ℝ)/3)≤4 := by
      calc
        _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by rw [Real.rpow_two]; norm_num
    have hV : (v^32)^((4:ℝ)/3)≤v^44 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hv0]
      change v^((32:ℝ)*(4/3))≤v^(44:ℕ)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hv1
      norm_num
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hv0 _)] at A
    exact A.trans (mul_le_mul h2 hV (Real.rpow_nonneg (pow_nonneg hv0 _) _) (by norm_num))
  have hR : Real.log r≤4*C*v^44 := by
    have H := mul_le_mul_of_nonneg_left hRpow hC
    exact hr.trans (by nlinarith only [H])
  calc
    _ ≤ (a+b)^4 := hP4
    _ ≤ 8*(a^4+b^4) := hAB
    _ ≤ _ := by
      have Ha : a^4=Real.log r := h4 _ hlogR0
      have Hb := hV4.trans hV46
      change 8*(a^4+b^4)≤(32*C+8)*v^44
      rw [Ha]
      nlinarith only [hR,Hb]

#print axioms pratt_early_short_run_long_tail_small_cutoff
end
end Pratt
