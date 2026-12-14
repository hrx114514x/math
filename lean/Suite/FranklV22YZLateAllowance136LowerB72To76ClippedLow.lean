import Suite.FranklV22YZLateCachedRawClippedEndpoints

namespace FranklV22YZLateAllowance136LowerB72To76ClippedLow
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB original_136_bandB_all_fitted_singletons)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateCachedRawClippedEndpoints
open FranklV22YZEarlyTangent (A0)

def xBand : QInterval := ⟨0.72,0.76⟩
def yLo : QInterval := ⟨0.856,0.88⟩
def yHi : QInterval := ⟨0.8595,0.88⟩
private theorem configB : coarseRowCheck profileB=true := by native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem b_clipped_low_numeric : clippedEnds profileB 0.856 0.8595 xBand yLo yHi 0.0001 12 = true := by
  native_decide

theorem actual_136_B_lower_72_to_76_clipped_low {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : Holds yLo y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  have X' := X
  have Y' := Y
  norm_num [Holds,xBand,yLo,Rat.cast_ofScientific] at X' Y'
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X'.1],by linarith [X'.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have B : x<((0.856:ℚ):ℝ) := by norm_num [Rat.cast_ofScientific]; linarith [X'.2]
  have D : ((0.856:ℚ):ℝ)≤y := Y.1
  have HY (h : ((0.8595:ℚ):ℝ)≤y) : Holds yHi y := ⟨h,Y.2⟩
  simpa only [Rat.cast_ofScientific] using clipped_endpoints_pair_sound (ql:=0.856) (qh:=0.8595) M A
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    Q X Y HY X0 Y0 B D W FIT
    (fun H=> (by norm_num : (0.0001:ℝ)<0.008).trans (original_136_bandB_all_fitted_singletons (w:=w) H))
    b_clipped_low_numeric

#print axioms actual_136_B_lower_72_to_76_clipped_low
end FranklV22YZLateAllowance136LowerB72To76ClippedLow
