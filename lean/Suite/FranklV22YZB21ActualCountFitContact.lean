import Suite.FranklV22YZB19BranchJoin
import Suite.FranklV22YZB19ActualCalibrationWindow

namespace FranklV22YZB21ActualCountFitContact
open Real Set
open FranklV22ShiftRatLog (lower upper directed_log)
open FranklV22YZEarlyRawTransfer (sourceA)
open FranklV22YZB18SlopePrice (Da edgeD edgeD_mono numeric_sourceA)
open FranklV22YZB19ActualCalibrationWindow (sourceA_lower initial_slope_formula
  initial_count_slope_monotone calibration_mono original_B19_calibration_window)
open FranklV22YZB19BranchJoin (edgeD_high after_join_is_edge)
open FranklV22YZB18CalibratedCountEndpoints (calibration calibration_legal ellAt)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZLateB18CountInterface (edge)

def lowerEdge629 : ℚ :=
  (0.551-0.12875)*lower (0.629/(1-0.629))+0.551*lower 2+
    0.03*(1/4)*lower ((1+(1-2*(1/4))*0.629)/(2*(1/4)+(1-2*(1/4))*0.629))+
    0.97*(1/8)*lower ((1+(1-2*(1/8))*0.629)/(2*(1/8)+(1-2*(1/8))*0.629))
def upperInitial669 : ℚ :=
  0.03*(1/4)*upper ((4-0.669)/0.669)+0.97*(1/8)*upper ((8-0.669)/0.669)-
    0.5525*lower ((1-0.669)/0.669)

theorem sample_gap : deriv (K0 0) 0.669 < (0.693:ℝ) ∧ 0.693<edgeD 0.629 := by
  have N : upperInitial669<(0.693:ℚ) ∧ (0.693:ℚ)<lowerEdge629 := by native_decide
  constructor
  · have A := (directed_log ((4-0.669)/0.669:ℚ) (by norm_num) (by native_decide)).2
    have B := (directed_log ((8-0.669)/0.669:ℚ) (by norm_num) (by native_decide)).2
    have C := (directed_log ((1-0.669)/0.669:ℚ) (by norm_num) (by native_decide)).1
    have S : log ((1-0.669)/0.669:ℝ)≤0 := log_nonpos (by norm_num) (by norm_num)
    have P := mul_le_mul_of_nonpos_right numeric_sourceA.le S
    have Q : (upperInitial669:ℝ)<0.693 := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.1
    unfold upperInitial669 at Q
    push_cast at A B C Q
    rw [initial_slope_formula (by norm_num)]
    linarith only [A,B,C,P,Q]
  · have A := (directed_log (0.629/(1-0.629):ℚ) (by norm_num) (by native_decide)).1
    have B := (directed_log (2:ℚ) (by norm_num) (by native_decide)).1
    have C := (directed_log ((1+(1-2*(1/4))*0.629)/(2*(1/4)+(1-2*(1/4))*0.629):ℚ)
      (by norm_num) (by native_decide)).1
    have D := (directed_log ((1+(1-2*(1/8))*0.629)/(2*(1/8)+(1-2*(1/8))*0.629):ℚ)
      (by norm_num) (by native_decide)).1
    have P := mul_le_mul_of_nonneg_right sourceA_lower.le
      (log_nonneg (show (1:ℝ)≤0.629/(1-0.629) by norm_num))
    have R := mul_le_mul_of_nonneg_right sourceA_lower.le (log_nonneg (by norm_num : (1:ℝ)≤2))
    have Q : (0.693:ℝ)<(lowerEdge629:ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.2
    unfold lowerEdge629 at Q
    push_cast at A B C D Q
    unfold edgeD Da
    linarith only [A,B,C,D,P,R,Q]

/-- Actual B.19(c) fitted contact sign, on the full original admissible m/q box.
Not the paper's tighter 0.07053 numeric slope gap, which is not needed here. -/
theorem original_calibrated_fit_positive_edge_slope {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    ellAt m q<edgeD q := by
  have m0 : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
  have q0 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  by_cases Low : q≤0.70
  · have H : calibration m q≤0.669 :=
      (calibration_mono m0.1 q0.1 M.2 Low).trans
        (show calibration 0.640 0.70≤(0.669:ℝ) by norm_num [calibration])
    have E := initial_count_slope_monotone (calibration_legal m0 q0) (by norm_num : (0.669:ℝ)∈Ioo 0 1) H
    have D := edgeD_mono (by norm_num : (0.629:ℝ)∈Ioo 0 1) q0 Q.1
    exact E.trans_lt (sample_gap.1.trans (sample_gap.2.trans_le D))
  · exact (original_B19_calibration_window M Q).2.trans
      (edgeD_high.trans_le (edgeD_mono (by norm_num : (0.70:ℝ)∈Ioo 0 1) q0 (le_of_not_ge Low)))

theorem original_calibrated_count_fit_edge_contact {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    φ (ellAt m q) (q^2)=W (ellAt m q) (q^2) (2*q*(1-q)) := by
  have q0 : 0<q := by linarith [Q.1]
  have q1 : q<1 := by linarith [Q.2]
  have Q2 : q^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos q0,pow_lt_one₀ q0.le q1 two_ne_zero⟩
  have H : ellAt m q≤edgeD (√(q^2)) := by
    rw [sqrt_sq q0.le]
    exact (original_calibrated_fit_positive_edge_slope M Q).le
  rw [after_join_is_edge Q2 H]
  congr 1
  unfold edge
  rw [sqrt_sq q0.le]
  ring

end FranklV22YZB21ActualCountFitContact
#print axioms FranklV22YZB21ActualCountFitContact.original_calibrated_count_fit_edge_contact
