import Suite.FranklV22YZB20UpperCrossing
import Suite.FranklV22ShiftRatEntropy
import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklV22YZB20ActualCommon
open Real Set Finset
open FranklV22YZEarlyRawTransfer (sourceS sourceθ sourceT sourceΓ bitEntropy_eq_bin)
open FranklV22YZLateS30RawAccount
open FranklV22YZB18LiteralIdentity (dh commonSlack)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedCurvature (entropySlope)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZB20CommonHinge
open FranklV22YZB20UpperCrossing
open FranklV22ShiftRatEntropy (Hlo bounded_h)

theorem original_common_k_range : 0≤originalK ∧ originalK<(0.7:ℝ) := by
  let p := sourceS*sourceS
  let u := sourceθ*sourceS+originalR*p
  have P : p∈Ioo (0:ℝ) 1 := by norm_num [p,sourceS]
  have U : u∈Ioo (0:ℝ) (1/2) := by
    norm_num [u,p,sourceS,sourceθ,originalR]
  have PU : p≤u := by norm_num [u,p,sourceS,sourceθ,originalR]
  have H1 := log_le_log (sub_pos.mpr (U.2.trans (by norm_num))) (sub_le_sub_left PU 1)
  have H2 := log_le_log P.1 PU
  have UP : u+u ≤ (1:ℝ) := (add_le_add U.2.le U.2.le).trans_eq (by norm_num)
  have H3 := log_le_log U.1 (le_sub_iff_add_le.mpr UP)
  have H4 := log_le_sub_one_of_pos (div_pos (sub_pos.mpr P.2) P.1)
  rw [log_div (sub_pos.mpr P.2).ne' P.1.ne'] at H4
  have H5 : (1-p)/p-1<(0.7:ℝ) := by norm_num [p,sourceS]
  change 0≤entropySlope p-entropySlope u ∧ entropySlope p-entropySlope u<0.7
  unfold entropySlope
  constructor <;> linarith only [H1,H2,H3,H4,H5]

theorem original_hinge_price_range : 0<dh ∧ dh<(0.27:ℝ) := by
  norm_num [dh,originalL,originalR,sourceT,sourceΓ,sourceS,sourceθ]

theorem A0_at_064_gt_one : 1<A0 (0.64:ℝ) := by
  have H := (bounded_h (0.64:ℚ) (by native_decide)).1
  have E : (0.64:ℚ)<Hlo 0.64 := by native_decide
  have N : (0.64:ℝ)<(Hlo 0.64:ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr E
  push_cast at H
  rw [FranklV22ShiftLateScalar.h_eq_bin,←bitEntropy_eq_bin] at H
  unfold A0
  apply (lt_div_iff₀ (show (0:ℝ)<0.64 by norm_num)).mpr
  linarith only [N,H]

noncomputable def tplus (m q : ℝ) := m*√(A0 (q^2)-originalK)
noncomputable def tminus (m q : ℝ) := √((tplus m q)^2-dh*0.09)
noncomputable def commonKernel (m q x : ℝ) :=
  commonPrice originalK (tplus m q) (tminus m q)
    (upperCrossing originalK (tplus m q)) (upperCrossing originalK (tminus m q)) dh x

theorem actual_common_root_parameters {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    0<tplus m q ∧ 0<tminus m q ∧
      (tminus m q)^2=(tplus m q)^2-dh*0.09 ∧
      (tminus m q)^2<(tplus m q)^2 ∧
      (tplus m q)^2≤FranklV22ShiftKernelJensen.kfun originalK (q^2) := by
  have M0 : 0<m := by linarith [M.1]
  have Q0 : 0<q := by linarith [Q.1]
  have QQ : q^2∈Ioc (0:ℝ) 1 := ⟨sq_pos_of_pos Q0,pow_le_one₀ Q0.le (by linarith [Q.2])⟩
  have QB : q^2≤0.64 := by nlinarith [mul_nonneg (sub_nonneg.mpr Q.2) (show 0≤q+0.8 by linarith)]
  have HA : 1<A0 (q^2) := A0_at_064_gt_one.trans_le
    (FranklV22YZLateActualFitWindowEndpoint.actual_A0_strict_closed.antitoneOn
      QQ (by norm_num) QB)
  have D : (0.3:ℝ)<A0 (q^2)-originalK := by linarith only [HA,original_common_k_range.2]
  have T0 : 0<tplus m q := mul_pos M0 (sqrt_pos.2 (by linarith only [D]))
  have TS : (tplus m q)^2=m^2*(A0 (q^2)-originalK) := by
    unfold tplus
    rw [mul_pow,sq_sqrt (show 0≤A0 (q^2)-originalK by linarith only [D])]
  have H : 0<(tplus m q)^2-dh*0.09 := by
    have A := mul_le_mul_of_nonneg_left D.le (sq_nonneg m)
    have B : (0.6112:ℝ)^2≤m^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr M.1) (show 0≤m+0.6112 by linarith)]
    rw [TS]
    linarith only [A,B,original_hinge_price_range.2]
  have TM : 0<tminus m q := sqrt_pos.2 H
  have TE : (tminus m q)^2=(tplus m q)^2-dh*0.09 := sq_sqrt H.le
  refine ⟨T0,TM,TE,?_,?_⟩
  · rw [TE]
    linarith only [original_hinge_price_range.1]
  · rw [TS,kfun_bitEntropy]
    have E : q^2*(A0 (q^2)-originalK)=bitEntropy (q^2)-originalK*q^2 := by
      unfold A0
      field_simp [(sq_pos_of_pos Q0).ne']
      <;> ring
    rw [←E]
    apply mul_le_mul_of_nonneg_right _ (by linarith only [D])
    nlinarith only [mul_nonneg (sub_nonneg.mpr MQ) (add_nonneg M0.le Q0.le)]

theorem original_B20_copied_common_slack_nonnegative
    {C I : Type*} [Fintype C] [Fintype I] [DecidableEq I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q : ℝ)
    (V0 : ∀ c,0≤v c) (V1 : ∑ c,v c=1)
    (W0 : ∀ c i,0≤w c i) (W1 : ∀ c,∑ i,w c i=1)
    (Z : ∀ c i,z c i∈Icc (0:ℝ) 1)
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) (MQ : m≤q) :
    0≤commonSlack m (historyCommonU v w z) (historyVar v w z m) (historyHinge v w z)
      (tplus m q) (∑ c,v c*(∑ i,w c i*commonKernel m q (z c i))) := by
  have QQ : q^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg q,pow_le_one₀ (by linarith [Q.1]) (by linarith [Q.2])⟩
  obtain ⟨TP,TM,R,LE1,LE2⟩ := actual_common_root_parameters M Q MQ
  have CP := actual_upper_crossing original_common_k_range.1 TP QQ LE2
  have CM := actual_upper_crossing original_common_k_range.1 TM QQ (LE1.le.trans LE2)
  have X := actual_original_common_hinge v w z originalK (tplus m q) (tminus m q)
    (upperCrossing originalK (tplus m q)) (upperCrossing originalK (tminus m q)) dh m
    V0 V1 W0 W1 Z TP.le TM.le CP CM R
  unfold commonSlack FranklV22YZB18LiteralIdentity.commonBaseline
  apply mul_nonneg (show 0≤originalL by norm_num [originalL,sourceT,sourceΓ,sourceS])
  unfold commonKernel
  linarith only [X]

end FranklV22YZB20ActualCommon
#print axioms FranklV22YZB20ActualCommon.original_B20_copied_common_slack_nonnegative

