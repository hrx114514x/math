import Suite.FranklV22YZS12WeightedSourceGate
import Suite.FranklV22YZAdaptiveSecondTier
namespace FranklV22YZS16GateFloor
open Real Set Finset FranklV22ShiftEntropyConcave FranklV22YZBreakpoints
open FranklV22ShiftRatLog FranklV22ShiftRatEntropy FranklV22YZActualSecondPlane FranklV22YZS12GateOptimizer
open scoped BigOperators

private theorem hnn (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0≤h x := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  exact binEntropy_nonneg hx.1 hx.2

private theorem log_small_floor : (0.34:ℝ)≤-log 0.71 ∧ -log 0.002≤(6.22:ℝ) := by
  have H := (directed_log (0.71:ℚ) (by norm_num) (by decide +kernel)).2
  have Q : (upper (0.71:ℚ):ℝ)≤(((-0.34:ℚ)):ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : upper (0.71:ℚ)≤ -0.34)
  have I := (directed_log (0.002:ℚ) (by norm_num) (by decide +kernel)).1
  have J : (((-6.22:ℚ)):ℝ)≤(lower (0.002:ℚ):ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : (-6.22:ℚ)≤lower (0.002:ℚ))
  norm_num at H Q I J ⊢
  exact ⟨by linarith only [H,Q],by linarith only [I,J]⟩

private theorem small_h_bound : h 0.002≤0.015 := by
  have A := (bounded_h (0.002:ℚ) (by decide +kernel)).2
  have B : (Hhi (0.002:ℚ):ℝ)≤((0.015:ℚ):ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : Hhi (0.002:ℚ)≤0.015)
  norm_num at A B ⊢
  exact A.trans B

private theorem h_le_x_log (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    h x≤x*(-log x+1) := by
  have U := log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hx1) : 0<(1-x)⁻¹)
  rw [log_inv] at U
  have V := mul_le_mul_of_nonneg_left U (sub_pos.mpr hx1).le
  rw [mul_sub,mul_inv_cancel₀ (sub_pos.mpr hx1).ne',mul_one] at V
  unfold h
  linarith only [V]

theorem true_g_h_floor (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    0.48*(h x-0.015)≤g x := by
  by_cases X : x≤0.002
  · have H : h x≤h 0.002 := by
      rw [FranklV22ShiftLateScalar.h_eq_bin]
      exact binEntropy_strictMonoOn.monotoneOn ⟨hx.1,X.trans (by norm_num)⟩
        ⟨by norm_num,by norm_num⟩ X
    linarith only [H,small_h_bound,show 0≤g x from sqrt_nonneg _]
  · have x0 : 0<x := (by norm_num : (0:ℝ)<0.002).trans (lt_of_not_ge X)
    by_cases Y : x≤0.71
    · let t := -log x
      have l : 0.34≤t := log_small_floor.1.trans (neg_le_neg (log_le_log x0 Y))
      have r : t≤6.22 := (neg_le_neg (log_le_log (by norm_num) (le_of_not_ge X))).trans log_small_floor.2
      have C : (0.48*(t+1))^2≤2*t := by
        nlinarith only [l,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
      have Z : 2*x^2*t≤h (x^2) := by
        have Q : 0≤1-x^2 := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),hx.2]
        have P : 1-x^2≤1 := by nlinarith only [sq_nonneg x]
        have L := mul_nonpos_of_nonneg_of_nonpos Q (log_nonpos Q P)
        unfold h t
        rw [log_pow]
        norm_num
        nlinarith only [L]
      have A : 0.48*x*(t+1)≤g x := by
        unfold g
        apply le_sqrt_of_sq_le
        calc
          _ = x^2*(0.48*(t+1))^2 := by ring
          _ ≤ x^2*(2*t) := mul_le_mul_of_nonneg_left C (sq_nonneg _)
          _ = _ := by ring
          _ ≤ _ := Z
      have H := h_le_x_log x x0 (Y.trans_lt (by norm_num))
      change h x≤x*(t+1) at H
      have V := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤0.48)
      calc
        _ ≤ 0.48*h x := by linarith
        _ ≤ 0.48*(x*(t+1)) := V
        _ = _ := by ring
        _ ≤ _ := A
    · have x2l : (1/2:ℝ)≤x^2 := (by norm_num : (1/2:ℝ)≤0.71^2).trans
        (pow_le_pow_left₀ (by norm_num) (le_of_not_ge Y) 2)
      have x2x : x^2≤x := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
      have U : h x≤h (x^2) := by
        rw [FranklV22ShiftLateScalar.h_eq_bin]
        exact binEntropy_strictAntiOn.antitoneOn ⟨by simpa [one_div] using x2l,x2x.trans hx.2⟩
          ⟨by simpa only [one_div] using x2l.trans x2x,hx.2⟩ x2x
      have H0 := hnn x hx
      have H1 : h x≤1 := by
        rw [FranklV22ShiftLateScalar.h_eq_bin]
        exact binEntropy_le_log_two.trans (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      have Z : h x≤g x := by
        unfold g
        apply le_sqrt_of_sq_le
        nlinarith only [mul_nonneg H0 (sub_nonneg.mpr H1),U]
      linarith only [Z,H0]
#print axioms true_g_h_floor

theorem actual_gate_floor_from_entropy {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (he : 0.09≤WAvg w (fun i=>h (x i))) :
    (0.001296:ℝ)≤actualWeightedOptimizer w x tr := by
  have T := sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset I))=>
    mul_le_mul_of_nonneg_left (true_g_h_floor (x i) (hx i)) (hw i))
  simp_rw [mul_left_comm (w _) 0.48,←mul_sum,mul_sub,sum_sub_distrib,←sum_mul,hW,one_mul] at T
  change 0.48*(WAvg w (fun i=>h (x i))-0.015)≤_ at T
  have G : (0.036:ℝ)≤∑ i,w i*g (x i) := by linarith only [he,T]
  have P := original_weighted_gate w x tr hw hW hx 0
  simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
    zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at P
  have R := (pow_le_pow_left₀ (by norm_num) G 2).trans P
  norm_num at R ⊢
  exact R
#print axioms actual_gate_floor_from_entropy
end FranklV22YZS16GateFloor
