import Suite.FranklV22YZLateAllowance136LowerMiddleTo89
import Suite.FranklV22YZLateAllowance136Upper40ToFittedQ
import Suite.FranklV22YZLateAllowance136TightLowerA50To58At89Left
import Suite.FranklV22YZLateAllowance136TightLowerB58To62At88
import Suite.FranklV22YZLateAllowance136TightLowerB62To66At88
import Suite.FranklV22YZLateAllowance136TightLowerA54To56At89To895
import Suite.FranklV22YZLateAllowance136TightLowerA54To56At895To90
import Suite.FranklV22YZLateAllowance136TightLowerA56To58At89To895
import Suite.FranklV22YZLateAllowance136TightLowerA56To58At895To90
import Suite.FranklV22YZLateAllowance136TightLowerB50To52At89To895
import Suite.FranklV22YZLateAllowance136TightLowerB50To52At895To90
import Suite.FranklV22YZLateAllowance136TightLowerB52To54At89To895
import Suite.FranklV22YZLateAllowance136TightLowerB52To54At895To90

namespace FranklV22YZLateS30Mid5060LowerAndAll
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_lower5066_through89 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.50:ℝ) 0.66) (Y : y∈Icc q (0.89:ℝ))
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  by_cases L : x≤(0.58:ℝ)
  · exact FranklV22YZLateAllowance136LowerMiddleTo89.actual_136_B_lower_middle_through89 Q ⟨X.1,L⟩ Y W F
  by_cases T : y≤(0.88:ℝ)
  · exact FranklV22YZLateAllowance136Lower5066To88.actual_136_B_lower5066_to88 Q X ⟨Y.1,T⟩ W F
  by_cases M : x≤(0.62:ℝ)
  · refine FranklV22YZLateAllowance136TightLowerB58To62At88.actual_136_B_lower_58_to_62_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB58To62At88.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le M
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB58To62At88.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge T).le Y.2
  · refine FranklV22YZLateAllowance136TightLowerB62To66At88.actual_136_B_lower_62_to_66_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB62To66At88.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB62To66At88.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge T).le Y.2
#print axioms actual_136_B_lower5066_through89

theorem actual_136_A_mid50_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.50:ℝ) 0.58) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases High : (0.90:ℝ)≤y
  · have H : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro High Y1
    exact FranklV22YZLateAllowance136Upper40ToFittedQ.actual_136_A_upper_40_to_fitted_q
      Q ((by norm_num : (0.40:ℝ)≤0.50).trans X.1) XY H W F
  have H90 : y≤(0.90:ℝ) := (lt_of_not_ge High).le
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.50).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases Low : y≤(0.89:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136LowerMiddleTo89.actual_136_A_lower_middle_through89 Q
          ⟨X.1,X.2.trans (by norm_num)⟩ ⟨QY,Low⟩ W F)
  have H89 : (0.89:ℝ)≤y := (lt_of_not_ge Low).le
  by_cases L : x≤(0.54:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136TightLowerA50To58At89Left.actual_136_A_lower_50_to_58_at_89 Q ?_ ?_ W F)
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA50To58At89Left.xBand,Rat.cast_ofScientific] using And.intro X.1 L
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA50To58At89Left.yBand,Rat.cast_ofScientific] using And.intro H89 H90
  have XL : (0.54:ℝ)≤x := (lt_of_not_ge L).le
  by_cases M : x≤(0.56:ℝ)
  · by_cases U : y≤(0.895:ℝ)
    · refine FranklV22YZLateAllowance136TightLowerA54To56At89To895.actual_136_A_lower_54to56at89to895 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA54To56At89To895.xBand,Rat.cast_ofScientific] using And.intro XL M
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA54To56At89To895.yBand,Rat.cast_ofScientific] using And.intro H89 U
    · refine FranklV22YZLateAllowance136TightLowerA54To56At895To90.actual_136_A_lower_54to56at895to90 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA54To56At895To90.xBand,Rat.cast_ofScientific] using And.intro XL M
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA54To56At895To90.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge U).le H90
  · by_cases U : y≤(0.895:ℝ)
    · refine FranklV22YZLateAllowance136TightLowerA56To58At89To895.actual_136_A_lower_56to58at89to895 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA56To58At89To895.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA56To58At89To895.yBand,Rat.cast_ofScientific] using And.intro H89 U
    · refine FranklV22YZLateAllowance136TightLowerA56To58At895To90.actual_136_A_lower_56to58at895to90 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA56To58At895To90.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA56To58At895To90.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge U).le H90
#print axioms actual_136_A_mid50_all_fitted

theorem actual_136_B_mid50_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.50:ℝ) 0.54) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases High : (0.90:ℝ)≤y
  · have H : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro High Y1
    exact FranklV22YZLateAllowance136Upper40ToFittedQ.actual_136_B_upper_40_to_fitted_q
      Q ((by norm_num : (0.40:ℝ)≤0.50).trans X.1) XY H W F
  have H90 : y≤(0.90:ℝ) := (lt_of_not_ge High).le
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.50).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases Low : y≤(0.89:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136LowerMiddleTo89.actual_136_B_lower_middle_through89 Q
          ⟨X.1,X.2.trans (by norm_num)⟩ ⟨QY,Low⟩ W F)
  have H89 : (0.89:ℝ)≤y := (lt_of_not_ge Low).le
  have XL : (0.50:ℝ)≤x := X.1
  by_cases M : x≤(0.52:ℝ)
  · by_cases U : y≤(0.895:ℝ)
    · refine FranklV22YZLateAllowance136TightLowerB50To52At89To895.actual_136_B_lower_50to52at89to895 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB50To52At89To895.xBand,Rat.cast_ofScientific] using And.intro XL M
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB50To52At89To895.yBand,Rat.cast_ofScientific] using And.intro H89 U
    · refine FranklV22YZLateAllowance136TightLowerB50To52At895To90.actual_136_B_lower_50to52at895to90 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB50To52At895To90.xBand,Rat.cast_ofScientific] using And.intro XL M
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB50To52At895To90.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge U).le H90
  · by_cases U : y≤(0.895:ℝ)
    · refine FranklV22YZLateAllowance136TightLowerB52To54At89To895.actual_136_B_lower_52to54at89to895 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB52To54At89To895.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB52To54At89To895.yBand,Rat.cast_ofScientific] using And.intro H89 U
    · refine FranklV22YZLateAllowance136TightLowerB52To54At895To90.actual_136_B_lower_52to54at895to90 Q ?_ ?_ W F
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB52To54At895To90.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le X.2
      · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB52To54At895To90.yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge U).le H90
#print axioms actual_136_B_mid50_all_fitted
end FranklV22YZLateS30Mid5060LowerAndAll
