import Suite.FranklV22YZB23K6SmallTail
import Suite.FranklV22YZB23K6SmallTailConstants
import Suite.FranklV22YZB23K6PositiveMoment
namespace FranklV22YZB23K6SmallTailU
open Real Set
open FranklV22YZB23K6SmallTailConstants (actual_K6_small_tail_constants)
open FranklV22YZB23K6PositiveMoment (actual_b_nonneg)
open FranklV22YZB23K6CommonCurvature (U rho)
open FranklV22YZB23K6CommonBranch (common g)
open FranklV22YZB23K6Moment (H H_series gamma_split)
open FranklV22YZB23K6ActualMomentTail (actual_M)
open FranklV22YZB20ActualCommon
open FranklV22YZB20ExactContact (actual_B20_contact_at_fit contact_le_actual_cutoff)
open FranklV22YZB20CommonHinge (commonPrice)
open FranklV22YZB20UpperCrossing (upperCrossing)
open FranklV22ShiftKernelGlue (minorant)
open FranklV22YZB18LiteralIdentity (M dh)
open FranklV22YZLateS30RawAccount (originalK originalL)
open FranklV22YZEarlyRawTransfer (sourceS sourceT sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklS31SmallRateTail (A0_nonneg A0_le_one_sub_log)

theorem H_mono {q p r : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (P : p∈Ioo (0:ℝ) 1) (R : r∈Ioo (0:ℝ) 1) (L : p≤r) : H q p≤H q r := by
  have B := (H_series (q:=q) P).summable.tsum_le_tsum
    (fun n=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.1.le L _) (actual_b_nonneg Q n))
    (H_series (q:=q) R).summable
  rwa [(H_series P).tsum_eq,(H_series R).tsum_eq] at B

theorem common_nonneg_below_fit {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : 0<x) (XQ : x≤q) : 0≤common q x := by
  have S : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have Q0 : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  have SQ : sourceS≤q := by norm_num [sourceS]; linarith [Q.1]
  obtain ⟨TP,TM,TE,TL,TF⟩ := actual_common_root_parameters S Q0 SQ
  have Q' : q∈Icc (0:ℝ) 1 := ⟨X.le.trans XQ,by linarith [Q.2]⟩
  have QP := contact_le_actual_cutoff Q' (by simpa only [pow_two] using TF)
  have QM := contact_le_actual_cutoff Q' (by simpa only [pow_two] using TL.le.trans TF)
  unfold common commonKernel commonPrice minorant
  apply div_nonneg _ (mul_nonneg (by norm_num [sourceS]) X.le)
  rw [if_pos (XQ.trans QP),if_pos (XQ.trans QM)]
  have D := mul_nonneg original_hinge_price_range.1.le X.le
  apply le_min
  · linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) TP.le)
      (sqrt_nonneg (FranklV22ShiftKernelJensen.kfun originalK (x*x)))]
  · linarith only [D,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) TM.le)
      (sqrt_nonneg (FranklV22ShiftKernelJensen.kfun originalK (x*x)))]

theorem actual_small_tail_U {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : x∈Ioc (0:ℝ) (1/2^28)) : -6*(-log x)-41≤U q x := by
  have XQ : x≤q := by have T := X.2; norm_num at T; linarith [Q.1]
  have X' : x∈Ioc (0:ℝ) 1 := ⟨X.1,XQ.trans (by linarith [Q.2])⟩
  have Q' : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have J : q*x∈Ioo (0:ℝ) 1 := ⟨mul_pos Q'.1 X.1,
    by nlinarith [mul_pos (show 0<1-q by linarith [Q.2]) X.1,X'.2]⟩
  have J0 : q^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos Q'.1,pow_lt_one₀ Q'.1.le (by linarith [Q.2]) two_ne_zero⟩
  have P := H_mono Q J J0 (by rw [pow_two]; exact mul_le_mul_of_nonneg_left XQ Q'.1.le)
  have NN := common_nonneg_below_fit Q X.1 XQ
  have L0 : 0≤originalL := by norm_num [originalL,sourceT,sourceΓ,sourceS]
  have SC : common q q=2*g q := actual_B20_contact_at_fit (by norm_num [sourceS])
    ⟨Q.1,by linarith [Q.2]⟩ (by norm_num [sourceS]; linarith [Q.1])
  obtain ⟨T0,T1,T2,T3,T4⟩ := actual_K6_small_tail_constants Q
  have PQ : A0 x-A0 q≤1-log x := by
    linarith only [A0_nonneg Q',A0_le_one_sub_log X']
  have E := mul_le_mul_of_nonneg_left PQ T0.le
  have F := mul_le_mul_of_nonneg_right T2.le (neg_nonneg.mpr (log_nonpos X.1.le X'.2))
  have G := mul_nonneg L0 NN
  unfold U
  rw [SC,gamma_split J,gamma_split J0,log_mul Q'.1.ne' X.1.ne',log_pow]
  norm_num
  nlinarith only [P,T1,T3,T4,E,F,G]
end FranklV22YZB23K6SmallTailU
#print axioms FranklV22YZB23K6SmallTailU.actual_small_tail_U

