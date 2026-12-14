import Suite.PrattResumeDyadicExceptionMass
import Suite.PrattResumeCarmichaelFinalScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1750000

theorem pratt_large_cutoff_numeric (C T : ℝ) (hC : 1≤C) (hT : 2≤T)
    (hLT : 1≤Real.log T) (hCLog : C*Real.log T≤T) :
    let V := C*T*Real.log T-Real.log 2
    C*T/4 ≤ V/Real.log V := by
  dsimp only
  let W := C*T*Real.log T
  let V := W-Real.log 2
  have h₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h20 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hA := mul_le_mul_of_nonneg_right hC (show 0≤T by positivity)
  have hB := mul_le_mul_of_nonneg_left hLT (show 0≤C*T by positivity)
  have hW2 : 2≤W := by dsimp [W]; linarith
  have hV2 : 1<V := by
    have h₂' := Real.log_two_lt_d9
    dsimp [V]
    linarith
  have hLog : 0<Real.log V := Real.log_pos hV2
  have hV : W/2≤V := by dsimp [V]; linarith
  have hVupper : V≤T^2 := by
    have H := mul_le_mul_of_nonneg_right hCLog (show 0≤T by positivity)
    dsimp [V,W]
    nlinarith only [h20,H]
  have hLogupper : Real.log V≤2*Real.log T := by
    have H := Real.log_le_log (by linarith : 0<V) hVupper
    rw [Real.log_pow] at H
    exact_mod_cast H
  apply (le_div_iff₀ hLog).mpr
  have H := mul_le_mul_of_nonneg_left hLogupper (show 0≤C*T/4 by positivity)
  have hEq : C*T/4*(2*Real.log T)=W/2 := by dsimp [W]; ring
  exact H.trans (hEq.trans_le hV)

theorem pratt_long_good_exponent_numeric (C T t : ℝ) (J : ℕ)
    (ht : 1≤t) (hJ : C*T≤J) : Real.exp (C*T*Real.log t)≤t^J := by
  have h : Real.exp ((J:ℝ)*Real.log t)=t^J := by
    rw [mul_comm, Real.exp_mul,Real.exp_log (show 0<t by linarith),Real.rpow_natCast]
  rw [←h]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ (Real.log_nonneg ht))

theorem pratt_large_cutoff_numeric_eventually (C : ℝ) (hC : 1≤C) :
    ∀ᶠ T : ℝ in atTop,
      2≤T ∧ 1≤Real.log T ∧ C*Real.log T≤T ∧
      C*T/4 ≤ (C*T*Real.log T-Real.log 2)/Real.log (C*T*Real.log T-Real.log 2) := by
  have hCp : 0<C := by linarith
  have hlog : ∀ᶠ T : ℝ in atTop, 1≤Real.log T := (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))
  have h := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop) (inv_pos.mpr hCp)
  filter_upwards [eventually_ge_atTop (2:ℝ),hlog,h] with T hT hL hb
  have hT' : 0≤T := by positivity
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hT',abs_of_nonneg (by linarith : 0≤Real.log T)] at hb
  have HC : C*Real.log T≤T := by
    rw [← div_eq_inv_mul] at hb
    simpa only [mul_comm] using (le_div_iff₀ hCp).mp hb
  exact ⟨hT,hL,HC,pratt_large_cutoff_numeric C T hC hT hL HC⟩

#print axioms pratt_large_cutoff_numeric_eventually
#print axioms pratt_long_good_exponent_numeric
end
end Pratt
