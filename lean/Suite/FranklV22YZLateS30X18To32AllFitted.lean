import Suite.FranklV22YZLateAllowance136LowX18To20LowerTo90
import Suite.FranklV22YZLateAllowance136Middle18To20FullUpper
import Suite.FranklV22YZLateAllowance136LowMidAllFittedRates
import Suite.FranklV22YZLateAllowance136Central08ToQ

namespace FranklV22YZLateS30X18To32AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x18to32_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.18:ℝ) 0.32) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.18).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  by_cases H : (0.20:ℝ)≤x
  · refine (by norm_num : (0:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136LowMidAllFittedRates.actual_136_A_low_mid_all_fitted Q ?_ Y0 XY W F)
    simpa only [Holds,FranklV22YZLateAllowance136LowMidLowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using And.intro H X.2
  have XR : x≤(0.20:ℝ) := (lt_of_not_ge H).le
  by_cases T : (0.94:ℝ)≤y
  · refine FranklV22YZLateAllowance136Middle18To20FullUpper.original_136_middle18to20_full_upper_A Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136Middle18To20TopClosed.topX,Rat.cast_ofScientific] using And.intro X.1 XR
    · simpa only [Holds,FranklV22YZLateAllowance136Middle18To20FullUpper.upperY,Rat.cast_one,Rat.cast_ofScientific] using And.intro T Y1
  by_cases M : (0.90:ℝ)≤y
  · exact FranklV22YZLateAllowance136Central08ToQ.actual_136_A_central_08_to_fitted_q Q
      ((by norm_num : (0.08:ℝ)≤0.18).trans X.1) XY ⟨M,(lt_of_not_ge T).le⟩ W F
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have Ylo := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  refine (by norm_num : (0:ℝ)<0.0005).trans
    (FranklV22YZLateAllowance136LowX18To20LowerTo90.actual_136_A_low18to20_lower_through90 Q ?_ ?_ W F)
  · simpa only [Holds,FranklV22YZLateAllowance136LowX18To20LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using And.intro X.1 XR
  · simpa only [Holds,FranklV22YZLateAllowance136LowX18To20LowerTo90.throughY,Rat.cast_ofScientific]
      using And.intro Ylo (lt_of_not_ge M).le
#print axioms actual_136_A_x18to32_all_fitted

theorem actual_136_B_x18to32_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.18:ℝ) 0.32) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.18).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  by_cases H : (0.20:ℝ)≤x
  · refine (by norm_num : (0:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136LowMidAllFittedRates.actual_136_B_low_mid_all_fitted Q ?_ Y0 XY W F)
    simpa only [Holds,FranklV22YZLateAllowance136LowMidLowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using And.intro H X.2
  have XR : x≤(0.20:ℝ) := (lt_of_not_ge H).le
  by_cases T : (0.94:ℝ)≤y
  · refine FranklV22YZLateAllowance136Middle18To20FullUpper.original_136_middle18to20_full_upper_B Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136Middle18To20TopClosed.topX,Rat.cast_ofScientific] using And.intro X.1 XR
    · simpa only [Holds,FranklV22YZLateAllowance136Middle18To20FullUpper.upperY,Rat.cast_one,Rat.cast_ofScientific] using And.intro T Y1
  by_cases M : (0.90:ℝ)≤y
  · exact FranklV22YZLateAllowance136Central08ToQ.actual_136_B_central_08_to_fitted_q Q
      ((by norm_num : (0.08:ℝ)≤0.18).trans X.1) XY ⟨M,(lt_of_not_ge T).le⟩ W F
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have Ylo := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  refine (by norm_num : (0:ℝ)<0.0005).trans
    (FranklV22YZLateAllowance136LowX18To20LowerTo90.actual_136_B_low18to20_lower_through90 Q ?_ ?_ W F)
  · simpa only [Holds,FranklV22YZLateAllowance136LowX18To20LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using And.intro X.1 XR
  · simpa only [Holds,FranklV22YZLateAllowance136LowX18To20LowerTo90.throughY,Rat.cast_ofScientific]
      using And.intro Ylo (lt_of_not_ge M).le
#print axioms actual_136_B_x18to32_all_fitted
end FranklV22YZLateS30X18To32AllFitted
