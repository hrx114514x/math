import Suite.FranklV22YZLateS30Mid40To62A40To58BAllFitted
import Suite.FranklV22YZLateAllowance136AllHighXSorted
import Suite.FranklV22YZLateAllowance136LowerMiddleTo89
import Suite.FranklV22YZLateAllowance136Upper40ToFittedQ
import Suite.FranklV22YZLateAllowance136TightLowerA62To64At89To895
import Suite.FranklV22YZLateAllowance136TightLowerA62To64At895To90
import Suite.FranklV22YZLateAllowance136TightLowerA64To66At89To895
import Suite.FranklV22YZLateAllowance136TightLowerA64To66At895To90

namespace FranklV22YZLateS30AAllFittedFrom40
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x40to66_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.40:ℝ) 0.66) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases L : x≤(0.62:ℝ)
  · exact FranklV22YZLateS30Mid40To62A40To58BAllFitted.actual_136_A_x40to62_all_fitted Q ⟨X.1,L⟩ XY Y1 W F
  have XL : (0.62:ℝ)≤x := (lt_of_not_ge L).le
  by_cases High : (0.90:ℝ)≤y
  · have H : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro High Y1
    exact FranklV22YZLateAllowance136Upper40ToFittedQ.actual_136_A_upper_40_to_fitted_q Q X.1 XY H W F
  have H90 : y≤(0.90:ℝ) := (lt_of_not_ge High).le
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.40).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases Low : y≤(0.89:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136LowerMiddleTo89.actual_136_A_lower_middle_through89 Q
          ⟨(by norm_num : (0.50:ℝ)≤0.62).trans XL,X.2.trans (by norm_num)⟩ ⟨QY,Low⟩ W F)
  have H89 : (0.89:ℝ)≤y := (lt_of_not_ge Low).le
  by_cases M : x≤(0.64:ℝ)
  · by_cases U : y≤(0.895:ℝ)
    · refine FranklV22YZLateAllowance136TightLowerA62To64At89To895.actual_136_A_lower_62to64at89to895 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA62To64At89To895.xBand,Rat.cast_ofScientific] using And.intro XL M
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA62To64At89To895.yBand,Rat.cast_ofScientific] using And.intro H89 U
    · refine FranklV22YZLateAllowance136TightLowerA62To64At895To90.actual_136_A_lower_62to64at895to90 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA62To64At895To90.xBand,Rat.cast_ofScientific] using And.intro XL M
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA62To64At895To90.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge U).le H90
  · by_cases U : y≤(0.895:ℝ)
    · refine FranklV22YZLateAllowance136TightLowerA64To66At89To895.actual_136_A_lower_64to66at89to895 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA64To66At89To895.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA64To66At89To895.yBand,Rat.cast_ofScientific] using And.intro H89 U
    · refine FranklV22YZLateAllowance136TightLowerA64To66At895To90.actual_136_A_lower_64to66at895to90 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA64To66At895To90.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA64To66At895To90.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge U).le H90
#print axioms actual_136_A_x40to66_all_fitted

theorem actual_136_A_all_fitted_from40 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : (0.40:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  rcases le_total x (0.66:ℝ) with M|H
  · exact actual_136_A_x40to66_all_fitted Q ⟨X,M⟩ XY Y1 W F
  · exact FranklV22YZLateAllowance136AllHighXSorted.actual_136_A_all_high_x_sorted Q H XY Y1 W F
#print axioms actual_136_A_all_fitted_from40

end FranklV22YZLateS30AAllFittedFrom40
