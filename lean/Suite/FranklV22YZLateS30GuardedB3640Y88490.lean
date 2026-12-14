import Suite.FranklV22YZLateGuardedExactBoxEnds

namespace FranklV22YZLateS30GuardedB3640Y88490
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateGuardedExactBoxEnds

def lowerX : QInterval := ⟨0.36,0.40⟩
def lowerY : QInterval := ⟨0.884,0.90⟩
private theorem configB : coarseRowCheck profileB=true := by native_decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem b_full_box : pairEnds profileB 0.856 0.8595 lowerX lowerY 0.0001 13 = true := by native_decide

theorem actual_b_full_box {x y q w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds lowerX x) (HY : Holds lowerY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  have XX := HX
  have YY := HY
  norm_num [Holds,lowerX,lowerY,Rat.cast_ofScientific] at XX YY
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [XX.1],by linarith [XX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [YY.1],by linarith [YY.2]⟩
  have XY : x<y := by linarith only [XX.2,YY.1]
  simpa only [Rat.cast_ofScientific] using actual_box_of_ends M A
    (ql:=0.856) (qh:=0.8595)
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    HQ HX HY X0 Y0 XY W FIT (by norm_num [lowerX,Rat.cast_ofScientific])
    (by norm_num [lowerY,Rat.cast_ofScientific]) b_full_box
#print axioms actual_b_full_box
end FranklV22YZLateS30GuardedB3640Y88490
