import Suite.FranklV22YZLateTightWeightCachedEndpoints
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateAllowance136LowX0125To025LowerSeam
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateTightWeightCachedEndpoints
open FranklV22YZEarlyTangent (A0)

def xBand : QInterval := ⟨0.0125,0.025⟩
def yBand : QInterval := ⟨0.88,0.90⟩
private theorem configA : coarseRowCheck profileA=true := by native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem a_endpoints_numeric : ends profileA 0.85 0.85225 xBand yBand 0.0005 15 = true := by native_decide
#print axioms a_endpoints_numeric

theorem actual_136_A_low0125to025_remaining_lower {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds xBand x) (Y : Holds yBand y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  have X' := X
  have Y' := Y
  norm_num [Holds,xBand,yBand,Rat.cast_ofScientific] at X' Y'
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X'.1],by linarith [X'.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have B : x<((0.85:ℚ):ℝ) := by norm_num [Rat.cast_ofScientific]; linarith [X'.2]
  have D : ((0.85225:ℚ):ℝ)<y := by norm_num [Rat.cast_ofScientific]; linarith [Y'.1]
  simpa only [Rat.cast_ofScientific] using endpoints_pair_sound (ql:=0.85) (qh:=0.85225) M A
    (by norm_num [qBandA,Rat.cast_ofScientific]) (by norm_num [qBandA,Rat.cast_ofScientific])
    Q X Y X0 Y0 B D W FIT a_endpoints_numeric

#print axioms actual_136_A_low0125to025_remaining_lower
private theorem configB : coarseRowCheck profileB=true := by native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem b_endpoints_numeric : ends profileB 0.856 0.8595 xBand yBand 0.0005 15 = true := by native_decide
#print axioms b_endpoints_numeric

theorem actual_136_B_low0125to025_remaining_lower {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : Holds yBand y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  have X' := X
  have Y' := Y
  norm_num [Holds,xBand,yBand,Rat.cast_ofScientific] at X' Y'
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X'.1],by linarith [X'.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have B : x<((0.856:ℚ):ℝ) := by norm_num [Rat.cast_ofScientific]; linarith [X'.2]
  have D : ((0.8595:ℚ):ℝ)<y := by norm_num [Rat.cast_ofScientific]; linarith [Y'.1]
  simpa only [Rat.cast_ofScientific] using endpoints_pair_sound (ql:=0.856) (qh:=0.8595) M A
    (by norm_num [qBandB,Rat.cast_ofScientific]) (by norm_num [qBandB,Rat.cast_ofScientific])
    Q X Y X0 Y0 B D W FIT b_endpoints_numeric

#print axioms actual_136_B_low0125to025_remaining_lower
end FranklV22YZLateAllowance136LowX0125To025LowerSeam

