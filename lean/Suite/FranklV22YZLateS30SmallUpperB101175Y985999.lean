import Suite.FranklV22YZLateTightWeightCachedEndpoints
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateAllowance136TailCoverage
namespace FranklV22YZLateS30SmallUpperB101175Y985999
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandB qBandB)
open FranklV22YZLateTightWeightCachedEndpoints (ends endpoints_pair_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZEarlyTangent (A0)
def boxX : QInterval := ⟨0.10,0.1175⟩
def boxY : QInterval := ⟨0.985,0.999⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem small_mid_B_numeric : ends profileB qBandB.lo qBandB.hi boxX boxY 0 14 = true := by native_decide
private theorem configB : coarseRowCheck profileB = true := by native_decide
theorem actual_small_upper_B {x y q w : ℝ}
    (HX : x∈Icc (0.10:ℝ) 0.1175) (HY : y∈Icc (0.985:ℝ) 0.999)
    (HQ : Holds qBandB q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : (0:ℝ)<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have A := (by norm_num : (0:ℝ)≤1).trans (coarseRowCheck_sound M configB).1
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [HX.1],by linarith [HX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [HY.1],by linarith [HY.2]⟩
  have Hx : Holds boxX x := by simpa only [Holds,boxX,Rat.cast_ofScientific] using HX
  have Hy : Holds boxY y := by simpa only [Holds,boxY,Rat.cast_ofScientific] using HY
  have L : x<(qBandB.lo:ℝ) := by norm_num [qBandB]; linarith [HX.2]
  have R : (qBandB.hi:ℝ)<y := by norm_num [qBandB]; linarith [HY.1]
  have q0 : (qBandB.lo:ℝ)∈Ioc (0:ℝ) 1 := by constructor <;> norm_num [qBandB]
  have q1 : (qBandB.hi:ℝ)∈Ioc (0:ℝ) 1 := by constructor <;> norm_num [qBandB]
  simpa only [Rat.cast_zero] using
    endpoints_pair_sound M A q0 q1 HQ Hx Hy X0 Y0 L R W FIT small_mid_B_numeric
end FranklV22YZLateS30SmallUpperB101175Y985999
#print axioms FranklV22YZLateS30SmallUpperB101175Y985999.actual_small_upper_B

