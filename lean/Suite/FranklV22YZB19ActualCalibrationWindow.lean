import Suite.FranklV22YZB18CalibratedCountEndpoints
import Suite.FranklV22ShiftRatEntropy

namespace FranklV22YZB19ActualCalibrationWindow
open Real Set
open FranklV22ShiftRatLog (lower upper normalized directed_log)
open FranklV22ShiftRatEntropy (Hlo bounded_h)
open FranklV22YZB18CalibratedCountEndpoints (calibration ellAt)
open FranklV22YZB18CountConvexity (first W_first W_second original_W_count_curvature)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZEarlyRawTransfer (sourceA bitEntropy_eq_bin)
open FranklV22YZB18SlopePrice (numeric_sourceA Da)

private theorem P0 : (0:ℝ)∈Ico 0 1 := by norm_num
private theorem Wzero : W 0 0=K0 0 := by funext t; simp [W]

theorem sourceA_lower : (0.551:ℝ)<sourceA := by
  have H4 := (bounded_h (1/4:ℚ) (by native_decide)).1
  have H8 := (bounded_h (1/8:ℚ) (by native_decide)).1
  have U := (directed_log (2:ℚ) (by norm_num) (by native_decide)).2
  have h : (0.551:ℚ)*upper 2 < 0.03*Hlo (1/4)+0.97*Hlo (1/8) := by native_decide
  have H : (0.551:ℝ)*(upper 2:ℝ) < 0.03*(Hlo (1/4):ℝ)+0.97*(Hlo (1/8):ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr h
  have L : (0:ℝ)<log 2 := log_pos (by norm_num)
  unfold sourceA
  apply (lt_div_iff₀ L).mpr
  push_cast at H4 H8 U
  rw [FranklV22ShiftLateScalar.h_eq_bin,←bitEntropy_eq_bin] at H4 H8
  linarith only [U,H,H4,H8]

theorem initial_count_slope_monotone : MonotoneOn (deriv (K0 0)) (Ioo (0:ℝ) 1) := by
  rw [←Wzero]
  have HH (t : ℝ) (T : t∈Ioo (0:ℝ) 1) := W_second (ell:=0) P0 (t:=t) (by simpa using T)
  have Da0 : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun t T=>(HH t T).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun t T=>(HH t T).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t T
    have A := original_W_count_curvature (ell:=0) P0 (t:=t) (by simpa using T)
    change 0≤deriv^[2] (W (0:ℝ) 0) t
    exact (div_nonneg (mul_nonneg (by norm_num) Da0) (by norm_num)).trans (A.1.trans A.2)

theorem initial_slope_formula {t : ℝ} (T : t∈Ioo (0:ℝ) 1) :
    deriv (K0 0) t =
    (0.03:ℝ)*(1/4)*log ((4-t)/t)+0.97*(1/8)*log ((8-t)/t)-
      sourceA*log ((1-t)/t) := by
  have H := W_first (ell:=0) P0 (t:=t) (by simpa using T)
  rw [←Wzero,H.deriv]
  unfold first FranklV22YZB18CountConvexity.pt FranklV22YZB18CountConvexity.vv
    FranklV10MaskedCurvature.entropySlope
  simp only [zero_add,sub_zero,div_one]
  have A (r : ℝ) (R : r>1) :
      log (1-(1/r)*t)-log ((1/r)*t) = log ((r-t)/t) := by
    have RR : 0<r := by linarith
    have Z : 0<t/r := div_pos T.1 RR
    have Y : t/r<1 := (div_lt_one RR).mpr (T.2.trans R)
    rw [show (1/r)*t=t/r by ring,←log_div (sub_pos.mpr Y).ne' Z.ne']
    congr 1
    field_simp [T.1.ne',RR.ne']
  rw [A 4 (by norm_num),A 8 (by norm_num),log_div (sub_pos.mpr T.2).ne' T.1.ne']

def lowerCheck : ℚ :=
  0.03*(1/4)*lower ((4-0.619)/0.619)+0.97*(1/8)*lower ((8-0.619)/0.619)-
    0.551*upper ((1-0.619)/0.619)
def upperCheck : ℚ :=
  0.03*(1/4)*upper ((4-0.712)/0.712)+0.97*(1/8)*upper ((8-0.712)/0.712)-
    0.5525*lower ((1-0.712)/0.712)

theorem source_window_samples :
    (0.58:ℝ)<deriv (K0 0) 0.619 ∧ deriv (K0 0) 0.712<0.80 := by
  have N : (0.58:ℚ)<lowerCheck ∧ upperCheck<0.80 := by native_decide
  constructor
  · have A := (directed_log ((4-0.619)/0.619:ℚ) (by norm_num) (by native_decide)).1
    have B := (directed_log ((8-0.619)/0.619:ℚ) (by norm_num) (by native_decide)).1
    have C := (directed_log ((1-0.619)/0.619:ℚ) (by norm_num) (by native_decide)).2
    have S : log ((1-0.619)/0.619:ℝ)≤0 := log_nonpos (by norm_num) (by norm_num)
    have P := mul_le_mul_of_nonpos_right sourceA_lower.le S
    have Q : (0.58:ℝ)<(lowerCheck:ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.1
    unfold lowerCheck at Q
    push_cast at A B C Q
    rw [initial_slope_formula (by norm_num)]
    linarith only [A,B,C,P,Q]
  · have A := (directed_log ((4-0.712)/0.712:ℚ) (by norm_num) (by native_decide)).2
    have B := (directed_log ((8-0.712)/0.712:ℚ) (by norm_num) (by native_decide)).2
    have C := (directed_log ((1-0.712)/0.712:ℚ) (by norm_num) (by native_decide)).1
    have S : log ((1-0.712)/0.712:ℝ)≤0 := log_nonpos (by norm_num) (by norm_num)
    have P := mul_le_mul_of_nonpos_right numeric_sourceA.le S
    have Q : (upperCheck:ℝ)<0.80 := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.2
    unfold upperCheck at Q
    push_cast at A B C Q
    rw [initial_slope_formula (by norm_num)]
    linarith only [A,B,C,P,Q]

theorem calibration_mono {m q m' q' : ℝ} (M : 0<m) (Q : 0<q) (A : m≤m') (B : q≤q') :
    calibration m q≤calibration m' q' := by
  have M' := M.trans_le A
  have Q' := Q.trans_le B
  calc
    _ ≤ calibration m' q := by
      unfold calibration
      apply (div_le_div_iff₀ (add_pos M Q) (add_pos M' Q)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr A) (sq_nonneg q)]
    _ ≤ _ := by
      unfold calibration
      apply (div_le_div_iff₀ (add_pos M' Q) (add_pos M' Q')).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr B) (sq_nonneg m')]

/-- The actual lower/upper band accepted by B.19's analytic envelope,
with the actual calibration ell evaluated by the K0 partial at t0. -/
theorem original_B19_calibration_window {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    (0.58:ℝ)<ellAt m q ∧ ellAt m q<0.80 := by
  have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have U := FranklV22YZB18CalibratedCountEndpoints.calibration_legal M' Q'
  have A : (0.619:ℝ)≤calibration m q :=
    (show (0.619:ℝ)≤calibration 0.6112 0.629 by norm_num [calibration]).trans
      (calibration_mono (by norm_num) (by norm_num) M.1 Q.1)
  have B : calibration m q≤0.712 :=
    (calibration_mono M'.1 Q'.1 M.2 Q.2).trans
      (show calibration 0.640 0.800≤(0.712:ℝ) by norm_num [calibration])
  exact ⟨source_window_samples.1.trans_le (initial_count_slope_monotone (by norm_num) U A),
    (initial_count_slope_monotone U (by norm_num) B).trans_lt source_window_samples.2⟩

end FranklV22YZB19ActualCalibrationWindow
#print axioms FranklV22YZB19ActualCalibrationWindow.original_B19_calibration_window

