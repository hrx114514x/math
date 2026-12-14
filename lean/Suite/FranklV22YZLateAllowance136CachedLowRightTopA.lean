import Suite.FranklV22YZLateAllowance136CachedLowRightTopSound

namespace FranklV22YZLateAllowance136CachedLowRightTopA
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCachedRawHybrid (band band_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)

open FranklV22YZLateAllowance136CachedLowRightTopSound (midX aboveY lowRightTopBand lowRightTopBand_sound)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem actual_136_low_right_topA_numeric : lowRightTopBand profileA qBandA 0.0001=true := by native_decide
private theorem configA : coarseRowCheck profileA=true := by native_decide

theorem actual_136_low_right_topA {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds midX x) (HY : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  simpa only [Rat.cast_ofScientific] using lowRightTopBand_sound M A HQ HX HY W Fit actual_136_low_right_topA_numeric

end FranklV22YZLateAllowance136CachedLowRightTopA
#print axioms FranklV22YZLateAllowance136CachedLowRightTopA.actual_136_low_right_topA
