import Suite.FranklV22YZLateAllowance136B58To60Dy
import Suite.FranklV22YZLateAllowance136B60To66Dy
import Suite.FranklV22YZLateS30Mid40To62A40To58BAllFitted
import Suite.FranklV22YZLateAllowance136AllHighXSorted

namespace FranklV22YZLateS30BAllFittedFrom40
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_all_fitted_from40 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : (0.40:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases H : (0.66:ℝ)≤x
  · exact FranklV22YZLateAllowance136AllHighXSorted.actual_136_B_all_high_x_sorted Q H XY Y1 W F
  have XR := (lt_of_not_ge H).le
  by_cases L : x≤(0.58:ℝ)
  · exact FranklV22YZLateS30Mid40To62A40To58BAllFitted.actual_136_B_x40to58_all_fitted Q ⟨X,L⟩ XY Y1 W F
  have XL := (lt_of_not_ge L).le
  by_cases T : (0.90:ℝ)≤y
  · have HY : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro T Y1
    exact FranklV22YZLateAllowance136Upper40ToFittedQ.actual_136_B_upper_40_to_fitted_q Q X XY HY W F
  have YR := (lt_of_not_ge T).le
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.40).trans_le X,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases U : y≤(0.89:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateS30Mid5060LowerAndAll.actual_136_B_lower5066_through89 Q
        ⟨(by norm_num : (0.50:ℝ)≤0.58).trans XL,XR⟩ ⟨QY,U⟩ W F)
  have YL := (lt_of_not_ge U).le
  by_cases M : x≤(0.60:ℝ)
  · refine FranklV22YZLateAllowance136B58To60Dy.actual_B_paid_58_to_60_lower_top Q ?_ ?_ F
    · simpa only [Holds,FranklV22YZLateAllowance136B58To60Dy.X,Rat.cast_ofScientific] using And.intro XL M
    · simpa only [Holds,FranklV22YZLateAllowance136B58To60Dy.Y,Rat.cast_ofScientific] using And.intro YL YR
  · refine FranklV22YZLateAllowance136B60To66Dy.actual_B_paid_60_to_66_lower_top Q ?_ ?_ F
    · simpa only [Holds,FranklV22YZLateAllowance136B60To66Dy.X,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le XR
    · simpa only [Holds,FranklV22YZLateAllowance136B60To66Dy.Y,Rat.cast_ofScientific] using And.intro YL YR
#print axioms actual_136_B_all_fitted_from40

end FranklV22YZLateS30BAllFittedFrom40
