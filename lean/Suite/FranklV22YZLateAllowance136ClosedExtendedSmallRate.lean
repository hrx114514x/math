import Suite.FranklV22YZLateAllowance136ExtendedTailCoverage
import Suite.FranklV22YZLateAllowance136TailReal
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateAllowance136ClosedExtendedSmallRate
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ExtendedSmallRate (cutoff)
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136ExtendedTailNative
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck)
open FranklV22YZLateAllowance136ExtendedTailCoverage
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)

theorem native_A_coarse : coarseRowCheck profileA=true := by native_decide
theorem native_B_coarse : coarseRowCheck profileB=true := by native_decide

theorem actual_profileA_extended_small_rate_strip {q x y w : ℝ} (HQ : Holds qBandA q)
    (Xlo : FranklV22YZLateAllowance136TailReal.cutoff<x) (Xd : x≤cutoff) (Y1 : y≤1)
    (QY : q≤y) (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<twoAtoms (indepWeight (profileA.m:ℝ)) sourceΓ (profileA.m:ℝ) trueK
      (profileA.tau:ℝ) trueDelta (beta/(profileA.m:ℝ)) (profileA.eta:ℝ)
      (offset profileA.allowance (profileA.m:ℝ)/(profileA.m:ℝ)^2) x y w := by
  have Q := HQ
  simp only [Holds,qBandA,Rat.cast_ofScientific] at Q
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have Qh : (((0.85225:ℚ):ℝ))∈Ioc (0:ℝ) 1 := by norm_num [Rat.cast_ofScientific]
  have Qu : q≤((0.85225:ℚ):ℝ) := by simpa only [Rat.cast_ofScientific] using Q.2
  have ylo : (0.85:ℝ)≤y := Q.1.trans QY
  have YY : y∈Ioc (0:ℝ) 1 := ⟨by linarith [ylo],Y1⟩
  have HY : Holds yA y := by simpa only [Holds,yA,Rat.cast_ofScientific,Rat.cast_one] using And.intro ylo Y1
  have X0 : 0<x := (by norm_num [FranklV22YZLateAllowance136TailReal.cutoff] : 0<FranklV22YZLateAllowance136TailReal.cutoff).trans Xlo
  have XL : x∈Ioo (0:ℝ) 1 := ⟨X0,Xd.trans_lt (by norm_num [cutoff])⟩
  exact actual_checked_whole_extended_small_rate M Q0 YY Qh Qu QY HY XL Xd
    (by linarith [ylo]) W Fit
    (by norm_num [profileA,Rat.cast_ofScientific]) (by norm_num [profileA,Rat.cast_ofScientific])
    (by norm_num [profileA,Rat.cast_ofScientific]) (by norm_num [profileA,Rat.cast_ofScientific])
    (by norm_num [profileA,Rat.cast_ofScientific]) (by norm_num [profileA,Rat.cast_ofScientific])
    native_A_coarse actual_tail_upper_coord_bool profileA_tail_actual_bool

theorem actual_profileB_extended_small_rate_strip {q x y w : ℝ} (HQ : Holds qBandB q)
    (Xlo : FranklV22YZLateAllowance136TailReal.cutoff<x) (Xd : x≤cutoff) (Y1 : y≤1)
    (QY : q≤y) (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<twoAtoms (indepWeight (profileB.m:ℝ)) sourceΓ (profileB.m:ℝ) trueK
      (profileB.tau:ℝ) trueDelta (beta/(profileB.m:ℝ)) (profileB.eta:ℝ)
      (offset profileB.allowance (profileB.m:ℝ)/(profileB.m:ℝ)^2) x y w := by
  have Q := HQ
  simp only [Holds,qBandB,Rat.cast_ofScientific] at Q
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have Qh : (((0.8595:ℚ):ℝ))∈Ioc (0:ℝ) 1 := by norm_num [Rat.cast_ofScientific]
  have Qu : q≤((0.8595:ℚ):ℝ) := by simpa only [Rat.cast_ofScientific] using Q.2
  have ylo : (0.856:ℝ)≤y := Q.1.trans QY
  have YY : y∈Ioc (0:ℝ) 1 := ⟨by linarith [ylo],Y1⟩
  have HY : Holds yB y := by simpa only [Holds,yB,Rat.cast_ofScientific,Rat.cast_one] using And.intro ylo Y1
  have X0 : 0<x := (by norm_num [FranklV22YZLateAllowance136TailReal.cutoff] : 0<FranklV22YZLateAllowance136TailReal.cutoff).trans Xlo
  have XL : x∈Ioo (0:ℝ) 1 := ⟨X0,Xd.trans_lt (by norm_num [cutoff])⟩
  exact actual_checked_whole_extended_small_rate M Q0 YY Qh Qu QY HY XL Xd
    (by linarith [ylo]) W Fit
    (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
    (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
    (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
    native_B_coarse actual_tail_upper_coord_bool profileB_tail_actual_bool

end FranklV22YZLateAllowance136ClosedExtendedSmallRate
#print axioms FranklV22YZLateAllowance136ClosedExtendedSmallRate.actual_profileA_extended_small_rate_strip
#print axioms FranklV22YZLateAllowance136ClosedExtendedSmallRate.actual_profileB_extended_small_rate_strip
