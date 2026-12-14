import Suite.FranklV22YZLateAllowance136Inner5066

namespace FranklV22YZLateAllowance136Inner5066B
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateActualFittedEndpointDispatch
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateFastCompactCover
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)

open FranklV22YZLateAllowance136Inner5066

private theorem configB : coarseRowCheck profileB=true := by native_decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
theorem inner_B_ends_numeric : ends profileB 0.856 0.8595 14=true := by native_decide

theorem actual_profileB_inner5066_paired_fast {x y q w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds lowerX x) (HY : Holds lowerY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  exact lower_fast_paid_of_ends (ql:=0.856) (qh:=0.8595) M A
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    HQ HX HY W FIT (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific]) inner_B_ends_numeric

#print axioms actual_profileB_inner5066_paired_fast
end FranklV22YZLateAllowance136Inner5066B
