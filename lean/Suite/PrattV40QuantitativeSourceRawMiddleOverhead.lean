import Suite.PrattV40QuantitativeSourceRawMiddleRecipients
import Suite.PrattV40QuantitativeSourceMiddleExceptionAsymptotic
import Suite.PrattV40QuantitativeSourceTypicalPowerThreshold

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 2500000 in
theorem source_raw_middle_overhead (A : ℝ) (hA : 1≤A) :
    ∀ᶠ T : ℝ in atTop,
      let N := ⌊T⌋₊
      let R := Real.log T
      let R₀ := Real.log N
      let e := 4*Real.log R₀/R₀
      let C := (56/5:ℝ)*Real.exp (-e*R₀)/(R₀*e)
      let Y := Pratt.prattSourceCutoff A T
      2≤N ∧ 1≤Y ∧ 0<e ∧ e≤1 ∧
      ((Nat.log 2 Y+1:ℕ):ℝ)*(Y:ℝ)^e*Real.exp (5*(N:ℝ))*Real.exp (C*(Nat.log 2 Y:ℝ))≤
       Real.exp ((20*(A+1)+6)*T*Real.log R) := by
  have hFloor := (tendsto_nat_floor_atTop (α:=ℝ))
  have hP := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hFloor).eventually
    (source_shift_stage_parameters 2 (by norm_num))
  have hR' := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))
  have hLog₀ := (Real.tendsto_log_atTop.comp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).comp hFloor)).eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [hP,hR',eventually_ge_atTop (max 8 (6*(2*A+3))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),hLog₀] with T hp hLog hT hR hLog0 
  simp only [Function.comp_apply] at hp hLog hR hLog0
  intro N R R₀ e C Y
  obtain ⟨he,he1,_,_,_,_,_,hC0,_⟩:=hp
  have hT8 : 8≤T := (le_max_left _ _).trans hT
  have hT4 : 4≤T := by linarith
  have hT0 : 0<T := by linarith
  obtain ⟨hN1,hN2,hR1,hR2⟩:=source_floor_scale_bounds T hT4
  have hN2' : 2≤N := by exact_mod_cast (show (2:ℝ)≤N by linarith)
  have hR₀ : 1≤R₀ := by linarith
  have hR₀0 : 0<R₀ := by linarith
  have hR0 : 0<R := by linarith
  have hC : C≤(14/5:ℝ)*R₀^(-4:ℝ) := source_shifted_exponent_formula R₀ hR₀0 hLog0
  have hRY := Pratt.pratt_source_cutoff_bounds A T hA hT4 (by linarith)
  have hY4 : 4≤Y := hRY.1
  have hY0 : 0<Y := by omega
  have hLogY : Real.log Y≤(A+1)*T*R := hRY.2.2
  have hLogY0 : 0≤Real.log Y := Real.log_nonneg (by exact_mod_cast hY0)
  have hLog2 : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLn : (Nat.log 2 Y:ℝ)≤2*Real.log Y := by
    refine (source_natLog_le_real_log_div Y hY0).trans ?_
    apply (div_le_iff₀ (show 0<Real.log 2 by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hLog2 hLogY0]
  have hE : (Y:ℝ)^e≤Real.exp (8*(A+1)*T*Real.log R) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hY0)]
    apply Real.exp_le_exp.mpr
    have eR : R*e≤8*Real.log R := by
      dsimp [e]
      rw [show R*(4*Real.log R₀/R₀)=R*(4*Real.log R₀)/R₀ by ring]
      apply (div_le_iff₀ hR₀0).mpr
      have H := Real.log_le_log hR₀0 hR2
      nlinarith [mul_le_mul_of_nonneg_left H (show 0≤4*R by positivity),
        mul_le_mul_of_nonneg_left hR1 (show 0≤8*Real.log R by linarith)]
    have H := mul_le_mul_of_nonneg_right hLogY he.le
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left eR (show 0≤(A+1)*T by positivity)])
  have hRaw : C*(Nat.log 2 Y:ℝ)≤12*(A+1)*T := by
    have hInv : R₀^(-4:ℝ)≤1/R₀ := by
      rw [Real.rpow_neg hR₀0.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,one_div]
      exact inv_anti₀ hR₀0 (by
        simpa only [pow_one] using pow_le_pow_right₀ hR₀ (by decide : 1≤4))
    have HC := hC.trans (mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ)≤14/5))
    have HS := hLn.trans (mul_le_mul_of_nonneg_left hLogY (by norm_num : (0:ℝ)≤2))
    have HRA : R/R₀≤2 := (div_le_iff₀ hR₀0).mpr (by linarith)
    calc
      _ ≤ ((14/5:ℝ)*(1/R₀))*(2*((A+1)*T*R)) :=
        mul_le_mul HC HS (Nat.cast_nonneg _) (by positivity)
      _ = ((28/5:ℝ)*(A+1)*T)*(R/R₀) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left HRA (by positivity)).trans (by nlinarith)
  have hLength : ((Nat.log 2 Y+1:ℕ):ℝ)≤Real.exp T := by
    have H := Real.pow_div_factorial_le_exp T hT0.le 3
    norm_num at H
    have hRT : R≤T := by dsimp [R]; linarith [Real.log_le_sub_one_of_pos hT0]
    have hAlog : Real.log Y≤(A+1)*T^2 := hLogY.trans ((mul_le_mul_of_nonneg_left hRT
      (show 0≤(A+1)*T by positivity)).trans_eq (by ring))
    have hTlarge := (le_max_right _ _).trans hT
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hTlarge (show 0≤T^2 by positivity)]
  refine ⟨hN2',by omega,he,he1,?_⟩
  refine (mul_le_mul (mul_le_mul (mul_le_mul hLength hE (by positivity) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN2 (by norm_num))) (by positivity) (by positivity))
    (Real.exp_le_exp.mpr hRaw) (by positivity) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (show 1≤Real.log R from hLog) (show 0≤(12*(A+1)+6)*T by positivity)]

#print axioms source_raw_middle_overhead
end
end QuantitativePratt
