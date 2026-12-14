import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateFastCompactCover
import Suite.FranklV22YZLateActualFitWindowEndpoint
import Suite.FranklV22YZLateAllowance136TailCoverage

namespace FranklV22YZLateAllowance136FastLowMidInterior
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (fastBand fastBand_sound genuinePaidPair)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)

def midX : QInterval := ⟨0.20,0.32⟩

def aboveY : QInterval := ⟨0.90,0.999⟩
def lowMidInteriorBand (r : Row) (Q : QInterval) (m : ℚ) : Bool :=
  fastBand r Q midX aboveY m 20

theorem lowMidInteriorBand_sound {r : Row} {Q : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds midX x) (HY : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : lowMidInteriorBand r Q margin=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  have X := HX
  have Y := HY
  norm_num [Holds,midX,aboveY,Rat.cast_ofScientific] at X Y
  have U : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have V : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y.1],by linarith [Y.2]⟩
  have L : x<y := by linarith [X.2,Y.1]
  have D := ne_of_gt (actual_A0_strict_closed U V L)
  exact fastBand_sound 20 M A HQ HX HY U V W D Fit H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem actual_136_low_mid_interiorA_numeric : lowMidInteriorBand profileA qBandA 0.0005=true := by native_decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem actual_136_low_mid_interiorB_numeric : lowMidInteriorBand profileB qBandB 0.0005=true := by native_decide

private theorem configA : coarseRowCheck profileA=true := by native_decide
private theorem configB : coarseRowCheck profileB=true := by native_decide

theorem actual_136_low_mid_interiorA {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds midX x) (HY : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  simpa only [Rat.cast_ofScientific] using lowMidInteriorBand_sound M A HQ HX HY W Fit actual_136_low_mid_interiorA_numeric

theorem actual_136_low_mid_interiorB {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds midX x) (HY : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  simpa only [Rat.cast_ofScientific] using lowMidInteriorBand_sound M A HQ HX HY W Fit actual_136_low_mid_interiorB_numeric

end FranklV22YZLateAllowance136FastLowMidInterior
#print axioms FranklV22YZLateAllowance136FastLowMidInterior.actual_136_low_mid_interiorA
#print axioms FranklV22YZLateAllowance136FastLowMidInterior.actual_136_low_mid_interiorB
