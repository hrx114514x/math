import Suite.FranklV22YZLateFastCompactCover
import Suite.FranklV22YZLateActualFitWindowEndpoint
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateAllowance136MiddleFast
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateFastCompactCover
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)

def Xband : QInterval := ⟨0.66,0.72⟩
def Yband : QInterval := ⟨0.90,0.94⟩

theorem actual_middle_of_fast_certificate {r : Row} {Q : QInterval} {margin : ℚ}
    {n : ℕ} {q x y w : ℝ} (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds Xband x) (HY : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : fastBand r Q Xband Yband margin n=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  have XX := HX
  have YY := HY
  norm_num [Holds,Xband,Yband,Rat.cast_ofScientific] at XX YY
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [XX.1],by linarith [XX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [YY.1],by linarith [YY.2]⟩
  have XY : x<y := by linarith [XX.2,YY.1]
  exact fastBand_sound n M A HQ HX HY X0 Y0 W
    (ne_of_gt (actual_A0_strict_closed X0 Y0 XY)) Fit H

private theorem configA : coarseRowCheck profileA=true := by native_decide
private theorem configB : coarseRowCheck profileB=true := by native_decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
theorem midA_fast_native : fastBand profileA qBandA Xband Yband 0.0015 16=true := by native_decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
theorem midB_fast_native : fastBand profileB qBandB Xband Yband 0.003 16=true := by native_decide

theorem actual_136_midA_fast {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds Xband x) (HY : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0015:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  simpa only [Rat.cast_ofScientific] using
    actual_middle_of_fast_certificate M A HQ HX HY W Fit midA_fast_native

theorem actual_136_midB_fast {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds Xband x) (HY : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.003:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  simpa only [Rat.cast_ofScientific] using
    actual_middle_of_fast_certificate M A HQ HX HY W Fit midB_fast_native

#print axioms actual_136_midA_fast
#print axioms actual_136_midB_fast
end FranklV22YZLateAllowance136MiddleFast
