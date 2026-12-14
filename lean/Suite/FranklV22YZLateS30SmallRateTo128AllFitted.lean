import Suite.FranklV22YZLateAllowance136WholeSmallRate
import Suite.FranklV22YZLateAllowance136ClosedExtendedSmallRate
import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateFastCompactCover

namespace FranklV22YZLateS30SmallRateTo128AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_small_128_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Ioc (0:ℝ) (1/128:ℝ)) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair profileA x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨X.1,X.2.trans (by norm_num)⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X.1.trans_le XY,Y1⟩
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by
    simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases T : x≤FranklV22YZLateAllowance136TailReal.cutoff
  · simpa only [genuinePaidPair] using
      FranklV22YZLateAllowance136WholeSmallRate.actual_profileA_whole_small_rate_tail Q X.1 T Y1 QY W F
  · have U : x≤FranklV22YZLateAllowance136ExtendedSmallRate.cutoff := by simpa only [FranklV22YZLateAllowance136ExtendedSmallRate.cutoff] using X.2
    simpa only [genuinePaidPair] using
      FranklV22YZLateAllowance136ClosedExtendedSmallRate.actual_profileA_extended_small_rate_strip Q (lt_of_not_ge T) U Y1 QY W F
#print axioms actual_136_A_small_128_all_fitted

theorem actual_136_B_small_128_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Ioc (0:ℝ) (1/128:ℝ)) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair profileB x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨X.1,X.2.trans (by norm_num)⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X.1.trans_le XY,Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by
    simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases T : x≤FranklV22YZLateAllowance136TailReal.cutoff
  · simpa only [genuinePaidPair] using
      FranklV22YZLateAllowance136WholeSmallRate.actual_profileB_whole_small_rate_tail Q X.1 T Y1 QY W F
  · have U : x≤FranklV22YZLateAllowance136ExtendedSmallRate.cutoff := by simpa only [FranklV22YZLateAllowance136ExtendedSmallRate.cutoff] using X.2
    simpa only [genuinePaidPair] using
      FranklV22YZLateAllowance136ClosedExtendedSmallRate.actual_profileB_extended_small_rate_strip Q (lt_of_not_ge T) U Y1 QY W F
#print axioms actual_136_B_small_128_all_fitted
end FranklV22YZLateS30SmallRateTo128AllFitted
