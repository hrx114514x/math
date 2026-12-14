import Suite.FranklV22YZLateAllowance136LowX475To49Y85To875A
import Suite.FranklV22YZLateAllowance136LowX475To49Y875To8875A
import Suite.FranklV22YZLateAllowance136LowX475To49Y8875To90A
import Suite.FranklV22YZLateAllowance136LowX475To49Y856To878B
import Suite.FranklV22YZLateAllowance136LowX475To49Y878To889B
import Suite.FranklV22YZLateAllowance136LowX475To49Y889To90B
import Suite.FranklV22YZLateAllowance136Upper40ToFittedQ
import Suite.FranklV22YZLateActualFittedEndpointDispatch

namespace FranklV22YZLateS30LowX475To49AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x475to49_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.475:ℝ) 0.49) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  rcases le_total (0.90:ℝ) y with High|Low
  · have H : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro High Y1
    exact FranklV22YZLateAllowance136Upper40ToFittedQ.actual_136_A_upper_40_to_fitted_q
      Q ((by norm_num : (0.40:ℝ)≤0.475).trans X.1) XY H W F
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by
    simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.475).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have H0 := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases Y0 : y≤(0.875:ℝ)
  · refine FranklV22YZLateAllowance136LowX475To49Y85To875A.actual_A_x475to49_y85to875 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y85To875A.xBand,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y85To875A.yLo,Rat.cast_ofScientific] using And.intro H0 Y0
  by_cases Y1 : y≤(0.8875:ℝ)
  · refine FranklV22YZLateAllowance136LowX475To49Y875To8875A.actual_A_x475to49_y875to8875 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y875To8875A.xBand,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y875To8875A.yLo,Rat.cast_ofScientific] using And.intro (lt_of_not_ge Y0).le Y1
  · refine FranklV22YZLateAllowance136LowX475To49Y8875To90A.actual_A_x475to49_y8875to90 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y8875To90A.xBand,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y8875To90A.yLo,Rat.cast_ofScientific] using And.intro (lt_of_not_ge Y1).le Low
#print axioms actual_136_A_x475to49_all_fitted

theorem actual_136_B_x475to49_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.475:ℝ) 0.49) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  rcases le_total (0.90:ℝ) y with High|Low
  · have H : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro High Y1
    exact FranklV22YZLateAllowance136Upper40ToFittedQ.actual_136_B_upper_40_to_fitted_q
      Q ((by norm_num : (0.40:ℝ)≤0.475).trans X.1) XY H W F
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by
    simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.475).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have H0 := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  by_cases Y0 : y≤(0.878:ℝ)
  · refine FranklV22YZLateAllowance136LowX475To49Y856To878B.actual_B_x475to49_y856to878 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y856To878B.xBand,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y856To878B.yLo,Rat.cast_ofScientific] using And.intro H0 Y0
  by_cases Y1 : y≤(0.889:ℝ)
  · refine FranklV22YZLateAllowance136LowX475To49Y878To889B.actual_B_x475to49_y878to889 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y878To889B.xBand,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y878To889B.yLo,Rat.cast_ofScientific] using And.intro (lt_of_not_ge Y0).le Y1
  · refine FranklV22YZLateAllowance136LowX475To49Y889To90B.actual_B_x475to49_y889to90 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y889To90B.xBand,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowX475To49Y889To90B.yLo,Rat.cast_ofScientific] using And.intro (lt_of_not_ge Y1).le Low
#print axioms actual_136_B_x475to49_all_fitted
end FranklV22YZLateS30LowX475To49AllFitted
