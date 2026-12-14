import Suite.FranklV22YZLateTightWeightCachedEndpoints
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateActualFittedEndpointDispatch
namespace FranklV22YZLateAllowance136Middle18To1875BUpper999Y985To995
open FranklV22YZIntervals FranklV22YZLateTightWeightCachedEndpoints
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136ActualCompact FranklV22YZLateAllowance136OriginalSingletons
def upperX : QInterval := ⟨0.18,0.1875⟩
def upperY : QInterval := ⟨0.985,0.995⟩
set_option maxRecDepth 12000 in
theorem native_profileB_upper999_y985to995_hybrid : ends profileB 0.856 0.8595 upperX upperY 0 10=true := by native_decide
open Real Set
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFirstOuterConfig (compareM αI trueIndependent)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)

theorem upper999_y985to995_original_profileB_from_certificate {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds upperX x) (Y : Holds upperY y) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : ends profileB 0.856 0.8595 upperX upperY 0 10=true) :
    0<genuinePaidPair profileB x y w := by
  have M : (profileB.m:ℝ)∈Ioo (0:ℝ) 1 := by norm_num [profileB,Rat.cast_ofScientific]
  have C := FranklV22YZLateFirstOuterFourRateNative.actual_clock_closed_coefficient_intervals.1
  have L : 0 ≤ trueIndependent := (by norm_num [αI,Rat.cast_ofScientific] :
    0 ≤ (αI.lo:ℝ)).trans C.1
  have M' : (compareM:ℝ)∈Ioo 0 1 := by norm_num [compareM,Rat.cast_ofScientific]
  have A : 0 ≤ indepWeight (profileB.m:ℝ) := L.trans
    (FranklV22YZLateOuterMeanTransport.actual_outer_independent_weight_monotone M' M
      (by norm_num [profileB,compareM,Rat.cast_ofScientific]))
  have hx := X
  have hy := Y
  norm_num [Holds,upperX,upperY,Rat.cast_ofScientific] at hx hy
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  simpa only [Rat.cast_zero] using
    (endpoints_pair_sound (ql:=0.856) (qh:=0.8595) M A
      (by norm_num [Rat.cast_ofScientific]) (by norm_num [Rat.cast_ofScientific])
      Q X Y X0 Y0
      (by norm_num [Rat.cast_ofScientific]; linarith [hx.2])
      (by norm_num [Rat.cast_ofScientific]; linarith [hy.1])
      W Fit H)

theorem original_136_B_middle18to1875_upper999_y985to995 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds upperX x) (Y : Holds upperY y) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w :=
  upper999_y985to995_original_profileB_from_certificate Q X Y W Fit native_profileB_upper999_y985to995_hybrid

#print axioms original_136_B_middle18to1875_upper999_y985to995
end FranklV22YZLateAllowance136Middle18To1875BUpper999Y985To995

