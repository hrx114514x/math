import Suite.PrattResumeCarmichaelActualEndpoint
import Mathlib.Data.Complex.ExponentialBounds

namespace Pratt
noncomputable section
set_option maxHeartbeats 1250000

theorem nat_log_two_real_comparison (Y : ℕ) (hY : 0<Y) :
    (Nat.log 2 (Y^2):ℝ)*Real.log 2 ≤ 2*Real.log (Y:ℝ) := by
  have hPY : 0<Y^2 := pow_pos hY _
  have hd : (2:ℕ)^Nat.log 2 (Y^2) ≤ Y^2 := Nat.pow_log_le_self 2 hPY.ne'
  have H : ((2:ℝ)^Nat.log 2 (Y^2))≤(Y:ℝ)^2 := by exact_mod_cast hd
  have hL := Real.log_le_log (show 0<(2:ℝ)^Nat.log 2 (Y^2) by positivity) H
  rw [Real.log_pow,Real.log_pow] at hL
  simpa using hL

theorem cutoffCarmichael_threshold_scale (Y J : ℕ) (T C : ℝ)
    (hY : 0<Y) (hC : 0≤C) (hT : 1≤T) (hLT : 1≤Real.log T)
    (hYtop : Real.log (Y:ℝ)≤C*T*Real.log T) (hJ : (J:ℝ)≤C*T+1) :
    ((J+1+Nat.log 2 (Y^2):ℕ):ℝ)≤(5*C+2)*T*Real.log T := by
  have H := nat_log_two_real_comparison Y hY
  have hLog : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hW : (Nat.log 2 (Y^2):ℝ)*(1/2:ℝ)≤2*C*T*Real.log T :=
    (mul_le_mul_of_nonneg_left hLog (by positivity)).trans (H.trans (by linarith only [hYtop]))
  have hZ : (1:ℝ)≤T*Real.log T := by nlinarith
  have hP : C*T≤C*T*Real.log T := le_mul_of_one_le_right (by positivity) hLT
  push_cast
  nlinarith only [hW,hZ,hP,hJ]

/-- On the upper square-root half of the original integer range, replacing
the ambient x by the integer n costs at most a factor four in the source
two-iterated-log scale. Written with real inputs to avoid floor losses. -/
theorem pratt_iterated_log_scale_upper_range (x n : ℝ) (hn : 1<n)
    (hnx : n≤x) (hSq : x≤n^2) (hT : 1≤Real.log (Real.log n))
    (hU : 1≤Real.log (Real.log (Real.log n))) :
    Real.log (Real.log x)*Real.log (Real.log (Real.log x))≤
      4*(Real.log (Real.log n)*Real.log (Real.log (Real.log n))) := by
  have hn0 : 0<n := by linarith
  have hx : 0<x := hn0.trans_le hnx
  have hLn : 0<Real.log n := Real.log_pos hn
  have hLx := hLn.trans_le (Real.log_le_log hn0 hnx)
  have hL2 : Real.log x≤2*Real.log n := by
    have H := Real.log_le_log hx hSq
    rw [Real.log_pow] at H
    simpa using H
  have hA : Real.log (Real.log x)≤Real.log 2+Real.log (Real.log n) := by
    have H := Real.log_le_log hLx hL2
    rwa [Real.log_mul (by norm_num) hLn.ne'] at H
  have h₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hX1 : 0<Real.log (Real.log x) := lt_of_lt_of_le (by nlinarith : (0:ℝ)<Real.log (Real.log n))
    (Real.log_le_log hLn (Real.log_le_log hn0 hnx))
  have hA' : Real.log (Real.log x)≤2*Real.log (Real.log n) := by linarith
  have hC : Real.log (Real.log (Real.log x))≤2*Real.log (Real.log (Real.log n)) := by
    have H := Real.log_le_log hX1 hA'
    rw [Real.log_mul (by norm_num) (by linarith only [hT])] at H
    linarith
  have hM := mul_le_mul hA' hC (by
    exact (show (0:ℝ)≤1 by norm_num).trans (hU.trans (Real.log_le_log (by linarith only [hT])
      (Real.log_le_log hLn (Real.log_le_log hn0 hnx))))) (by positivity)
  convert hM using 1 <;> ring

#print axioms cutoffCarmichael_threshold_scale
#print axioms pratt_iterated_log_scale_upper_range
end
end Pratt
