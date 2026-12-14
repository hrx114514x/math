import Suite.FranklV22YZLateCachedRawClippedEndpoints

namespace FranklV22YZLateAllowance136LowerA58To66ClippedLow
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA original_136_bandA_all_fitted_singletons)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateCachedRawClippedEndpoints
open FranklV22YZEarlyTangent (A0)

def xBand : QInterval := ⟨0.58,0.66⟩
def yLo : QInterval := ⟨0.85,0.88⟩
def yHi : QInterval := ⟨0.85225,0.88⟩
private theorem configA : coarseRowCheck profileA=true := by native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem a_clipped_low_numeric : clippedEnds profileA 0.85 0.85225 xBand yLo yHi 0.0001 12 = true := by
  native_decide

theorem actual_136_A_lower_58_to_66_clipped_low {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds xBand x) (Y : Holds yLo y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  have X' := X
  have Y' := Y
  norm_num [Holds,xBand,yLo,Rat.cast_ofScientific] at X' Y'
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X'.1],by linarith [X'.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have B : x<((0.85:ℚ):ℝ) := by norm_num [Rat.cast_ofScientific]; linarith [X'.2]
  have D : ((0.85:ℚ):ℝ)≤y := Y.1
  have HY (h : ((0.85225:ℚ):ℝ)≤y) : Holds yHi y := ⟨h,Y.2⟩
  simpa only [Rat.cast_ofScientific] using clipped_endpoints_pair_sound (ql:=0.85) (qh:=0.85225) M A
    (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
    Q X Y HY X0 Y0 B D W FIT
    (fun H=> (by norm_num : (0.0001:ℝ)<0.005).trans (original_136_bandA_all_fitted_singletons (w:=w) H))
    a_clipped_low_numeric

#print axioms actual_136_A_lower_58_to_66_clipped_low
end FranklV22YZLateAllowance136LowerA58To66ClippedLow
