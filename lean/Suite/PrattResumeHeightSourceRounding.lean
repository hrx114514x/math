import Suite.PrattResumeHeightActualDyads
import Mathlib.Algebra.Order.Floor.Semiring

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def prattSourceCutoff (C T : ℝ) : ℕ := ⌈Real.exp (C*T*Real.log T)⌉₊
def prattSourceDepth (C T : ℝ) : ℕ := ⌈C*T⌉₊

theorem pratt_source_cutoff_exact (C T : ℝ) (q : ℕ) :
    prattSourceCutoff C T≤q ↔ Real.exp (C*T*Real.log T)≤q :=
  Nat.ceil_le

theorem pratt_source_depth_bounds (C T : ℝ) (h : 0≤C*T) :
    C*T≤prattSourceDepth C T ∧ (prattSourceDepth C T:ℝ)≤C*T+1 := by
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one h).le⟩

theorem pratt_source_cutoff_bounds (C T : ℝ) (hC : 1≤C) (hT : 4≤T) (hLT : 1≤Real.log T) :
    4≤prattSourceCutoff C T ∧ Real.exp (C*T*Real.log T)≤prattSourceCutoff C T ∧
      Real.log (prattSourceCutoff C T:ℝ)≤(C+1)*T*Real.log T := by
  let W := C*T*Real.log T
  have H0 := mul_le_mul_of_nonneg_right hC (show 0≤T by positivity)
  have H1 := mul_le_mul_of_nonneg_left hLT (show 0≤C*T by positivity)
  have hW : 4≤W := by dsimp [W]; linarith
  have h4 : (4:ℝ)≤Real.exp W := by
    have h := Real.add_one_le_exp W
    linarith
  have hA : Real.exp W≤(prattSourceCutoff C T:ℝ) := Nat.le_ceil _
  have hCeil : 0<(prattSourceCutoff C T:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hA
  have hB : (prattSourceCutoff C T:ℝ)≤2*Real.exp W := by
    have hn : 1≤Real.exp W := by linarith
    have H := (Nat.ceil_lt_add_one (Real.exp_pos W).le).le
    change (prattSourceCutoff C T:ℝ)≤Real.exp W+1 at H
    linarith only [H,hn]
  have hLog := Real.log_le_log hCeil hB
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hLog
  have hp : 1≤T*Real.log T := by
    have h := mul_le_mul_of_nonneg_left hLT (show 0≤T by positivity)
    linarith
  have hh : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  refine ⟨by exact_mod_cast h4.trans hA,hA,?_⟩
  dsimp [W] at hLog
  nlinarith only [hLog,hp,hh]

theorem pratt_actual_full_height_threshold (C T : ℝ) (hC : 1≤C) (hT : 4≤T)
    (hLT : 1≤Real.log T) (p : ℕ) (hp : p.Prime)
    (hSmall : cutoffHeight (prattSourceCutoff C T) p < prattSourceDepth C T) :
    (height p:ℝ)≤(5*(C+1)+2)*T*Real.log T := by
  have hY := pratt_source_cutoff_bounds C T hC hT hLT
  let Y := prattSourceCutoff C T
  let J := prattSourceDepth C T
  have hYp : 0<Y := by change 0<prattSourceCutoff C T; omega
  have hJ : (J:ℝ)≤(C+1)*T+1 := by
    have H := (pratt_source_depth_bounds C T (by positivity)).2
    change (J:ℝ)≤C*T+1 at H
    nlinarith only [H,hT]
  have HH := cutoffCarmichael_threshold_scale Y J T (C+1) hYp (by linarith) (by linarith) hLT hY.2.2 hJ
  have Hp : height p ≤ J+1+Nat.log 2 (Y^2) := by
    have H := height_le_cutoffHeight_add_log Y p hp
    change cutoffHeight Y p<J at hSmall
    have HY : Y≤Y^2 := by
      rw [pow_two]
      have hp : 1≤Y := by omega
      simpa only [one_mul] using Nat.mul_le_mul_right Y hp
    have HM := Nat.log_mono_right (b:=2) HY
    omega
  exact (by exact_mod_cast Hp : (height p:ℝ)≤((J+1+Nat.log 2 (Y^2):ℕ):ℝ)).trans HH

#print axioms pratt_source_cutoff_exact
#print axioms pratt_actual_full_height_threshold
end
end Pratt
