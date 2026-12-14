import Suite.FranklV22YZLateCachedRawClippedEndpoints

namespace FranklV22YZLateAllowance136LowX475To49Y878To889B
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB genuineSingleton original_136_bandB_all_fitted_singletons)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateCachedRawClippedEndpoints
open FranklV22YZEarlyTangent (A0)

def xBand : QInterval := ⟨0.475,0.49⟩
def yLo : QInterval := ⟨0.878,0.889⟩
def yHi : QInterval := ⟨0.878,0.889⟩
private theorem configB : coarseRowCheck profileB=true := by native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem b_clipped_low_numeric : clippedEnds profileB 0.856 0.8595 xBand yLo yHi 0 12 = true := by
  native_decide

theorem actual_B_x475to49_y878to889 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : Holds yLo y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  have X' := X
  have Y' := Y
  norm_num [Holds,xBand,yLo,Rat.cast_ofScientific] at X' Y'
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X'.1],by linarith [X'.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have B : x<((0.856:ℚ):ℝ) := by norm_num [Rat.cast_ofScientific]; linarith [X'.2]
  have D : ((0.856:ℚ):ℝ)≤y := by norm_num [Rat.cast_ofScientific]; linarith [Y'.1]
  have HY (_h : ((0.8595:ℚ):ℝ)≤y) : Holds yHi y := Y
  simpa only [Rat.cast_ofScientific, Rat.cast_zero] using clipped_endpoints_pair_sound (ql:=0.856) (qh:=0.8595) M A
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    Q X Y HY X0 Y0 B D W FIT
    (fun H => by
      have hs : (0:ℝ)<genuineSingleton profileB y w :=
        (show (0:ℝ)<0.008 by norm_num).trans (original_136_bandB_all_fitted_singletons (w:=w) H)
      simpa only [Rat.cast_zero] using hs)
    b_clipped_low_numeric

#print axioms actual_B_x475to49_y878to889
end FranklV22YZLateAllowance136LowX475To49Y878To889B

