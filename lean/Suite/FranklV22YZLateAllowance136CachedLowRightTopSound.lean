import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateFastCachedRawHybrid
import Suite.FranklV22YZLateActualFitWindowEndpoint
import Suite.FranklV22YZLateAllowance136TailCoverage

namespace FranklV22YZLateAllowance136CachedLowRightTopSound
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

def midX : QInterval := ⟨0.32,0.40⟩

def aboveY : QInterval := ⟨0.999,1⟩
def lowRightTopBand (r : Row) (Q : QInterval) (m : ℚ) : Bool :=
  band r Q midX aboveY m 20

theorem lowRightTopBand_sound {r : Row} {Q : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds midX x) (HY : Holds aboveY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : lowRightTopBand r Q margin=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  have X := HX
  have Y := HY
  norm_num [Holds,midX,aboveY,Rat.cast_ofScientific] at X Y
  have U : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have V : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y.1],by linarith [Y.2]⟩
  have L : x<y := by linarith [X.2,Y.1]
  have D := ne_of_gt (actual_A0_strict_closed U V L)
  exact band_sound 20 M A HQ HX HY U V W D Fit H

end FranklV22YZLateAllowance136CachedLowRightTopSound
