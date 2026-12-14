import Suite.FranklV22YZLateCachedRawEndpoints
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateAllowance136TailCoverage
namespace FranklV22YZLateS30SmallUpperA080100Y98125985625
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateCachedRawEndpoints (ends endpoints_pair_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZEarlyTangent (A0)
def boxX : QInterval := ⟨0.08,0.10⟩
def boxY : QInterval := ⟨0.98125,0.985625⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem small_mid_A_numeric : ends profileA qBandA.lo qBandA.hi boxX boxY 0 14 = true := by native_decide
private theorem configA : coarseRowCheck profileA = true := by native_decide
theorem actual_small_upper_A {x y q w : ℝ}
    (HX : x∈Icc (0.08:ℝ) 0.10) (HY : y∈Icc (0.98125:ℝ) 0.985625)
    (HQ : Holds qBandA q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configA).1
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [HX.1],by linarith [HX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [HY.1],by linarith [HY.2]⟩
  have Hx : Holds boxX x := by simpa only [Holds,boxX,Rat.cast_ofScientific] using HX
  have Hy : Holds boxY y := by simpa only [Holds,boxY,Rat.cast_ofScientific] using HY
  have L : x<(qBandA.lo:ℝ) := by norm_num [qBandA]; linarith [HX.2]
  have R : (qBandA.hi:ℝ)<y := by norm_num [qBandA]; linarith [HY.1]
  have q0 : (qBandA.lo:ℝ)∈Ioc (0:ℝ) 1 := by constructor <;> norm_num [qBandA]
  have q1 : (qBandA.hi:ℝ)∈Ioc (0:ℝ) 1 := by constructor <;> norm_num [qBandA]
  simpa only [Rat.cast_zero] using
    endpoints_pair_sound M A q0 q1 HQ Hx Hy X0 Y0 L R W FIT small_mid_A_numeric
end FranklV22YZLateS30SmallUpperA080100Y98125985625
#print axioms FranklV22YZLateS30SmallUpperA080100Y98125985625.actual_small_upper_A

