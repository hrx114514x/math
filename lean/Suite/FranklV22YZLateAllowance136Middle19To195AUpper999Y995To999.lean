import Suite.FranklV22YZLateFastCachedRawHybrid
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateActualFittedEndpointDispatch
namespace FranklV22YZLateAllowance136Middle19To195AUpper999Y995To999
open FranklV22YZIntervals FranklV22YZLateFastCachedRawHybrid
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136ActualCompact FranklV22YZLateAllowance136OriginalSingletons
def upperX : QInterval := ⟨0.19,0.195⟩
def upperY : QInterval := ⟨0.995,0.999⟩
set_option maxRecDepth 12000 in
theorem native_profileA_upper999_y995to999_hybrid : band profileA qBandA upperX upperY 0 8=true := by native_decide
open Real Set
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFirstOuterConfig (compareM αI trueIndependent)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)

theorem upper999_y995to999_original_profileA_from_certificate {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds upperX x) (Y : Holds upperY y) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : band profileA qBandA upperX upperY 0 8=true) :
    0<genuinePaidPair profileA x y w := by
  have M : (profileA.m:ℝ)∈Ioo (0:ℝ) 1 := by norm_num [profileA,Rat.cast_ofScientific]
  have C := FranklV22YZLateFirstOuterFourRateNative.actual_clock_closed_coefficient_intervals.1
  have L : 0 ≤ trueIndependent := (by norm_num [αI,Rat.cast_ofScientific] :
    0 ≤ (αI.lo:ℝ)).trans C.1
  have M' : (compareM:ℝ)∈Ioo 0 1 := by norm_num [compareM,Rat.cast_ofScientific]
  have A : 0 ≤ indepWeight (profileA.m:ℝ) := L.trans
    (FranklV22YZLateOuterMeanTransport.actual_outer_independent_weight_monotone M' M
      (by norm_num [profileA,compareM,Rat.cast_ofScientific]))
  have hx := X
  have hy := Y
  norm_num [Holds,upperX,upperY,Rat.cast_ofScientific] at hx hy
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have D : A0 x≠A0 y := ne_of_gt (actual_A0_strict_closed X0 Y0 (by linarith [hx.2,hy.1]))
  simpa only [Rat.cast_zero] using band_sound 8 M A Q X Y X0 Y0 W D Fit H

theorem original_136_A_middle19to195_upper999_y995to999 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds upperX x) (Y : Holds upperY y) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w :=
  upper999_y995to999_original_profileA_from_certificate Q X Y W Fit native_profileA_upper999_y995to999_hybrid

#print axioms original_136_A_middle19to195_upper999_y995to999
end FranklV22YZLateAllowance136Middle19To195AUpper999Y995To999

