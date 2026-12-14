import Suite.FranklV22YZLateS30AAllFittedFrom40
import Suite.FranklV22YZLateS30X175To32AllFitted
import Suite.FranklV22YZLateS30GuardedA3234Y88490
import Suite.FranklV22YZLateS30GuardedA3440Y88490
import Suite.FranklV22YZLateAllowance136LowY3240Floor884
import Suite.FranklV22YZLateAllowance136Upper20ToFittedQ

namespace FranklV22YZLateS30AAllFittedFrom175
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_all_fitted_from175 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : (0.175:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases T : (0.40:ℝ)≤x
  · exact FranklV22YZLateS30AAllFittedFrom40.actual_136_A_all_fitted_from40 Q T XY Y1 W F
  have XR : x≤(0.40:ℝ) := (lt_of_not_ge T).le
  by_cases B : x≤(0.32:ℝ)
  · exact FranklV22YZLateS30X175To32AllFitted.actual_136_A_x175to32_all_fitted Q ⟨X,B⟩ XY Y1 W F
  have XL : (0.32:ℝ)≤x := (lt_of_not_ge B).le
  by_cases H : (0.90:ℝ)≤y
  · have HY : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro H Y1
    exact FranklV22YZLateAllowance136Upper20ToFittedQ.actual_136_A_upper_20_to_fitted_q Q ((by norm_num : (0.20:ℝ)≤0.32).trans XL) XY HY W F
  have YR : y≤(0.90:ℝ) := (lt_of_not_ge H).le
  by_cases Lo : y≤(0.884:ℝ)
  · have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.175).trans_le X,XY.trans Y1⟩
    have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
    have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
    have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
    have Y0lo := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
    refine (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136LowY3240Floor884.actual_profileA_lowY3240Floor884_paired_fast Q ?_ ?_ W F)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3240Floor884.lowerX,Rat.cast_ofScientific] using And.intro XL XR
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3240Floor884.lowerY,Rat.cast_ofScientific] using And.intro Y0lo Lo
  have YL : (0.884:ℝ)≤y := (lt_of_not_ge Lo).le
  by_cases C : x≤(0.34:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateS30GuardedA3234Y88490.actual_a_full_box Q ?_ ?_ W F)
    · simpa only [Holds,FranklV22YZLateS30GuardedA3234Y88490.lowerX,Rat.cast_ofScientific] using And.intro XL C
    · simpa only [Holds,FranklV22YZLateS30GuardedA3234Y88490.lowerY,Rat.cast_ofScientific] using And.intro YL YR
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateS30GuardedA3440Y88490.actual_a_full_box Q ?_ ?_ W F)
    · simpa only [Holds,FranklV22YZLateS30GuardedA3440Y88490.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge C).le XR
    · simpa only [Holds,FranklV22YZLateS30GuardedA3440Y88490.lowerY,Rat.cast_ofScientific] using And.intro YL YR
#print axioms actual_136_A_all_fitted_from175
end FranklV22YZLateS30AAllFittedFrom175
