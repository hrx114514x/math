import Suite.FranklV22YZLateAllowance136Middle17To175AFullUpper
import Suite.FranklV22YZLateAllowance136Middle17To175BFullUpper
import Suite.FranklV22YZLateS30AAllFittedFrom175
import Suite.FranklV22YZLateS30BAllFittedFrom175
import Suite.FranklV22YZLateAllowance136AllSmallThrough94

namespace FranklV22YZLateS30BothAllFittedFrom17
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_all_fitted_from17 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : (0.17:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases H : (0.175:ℝ)≤x
  · exact FranklV22YZLateS30AAllFittedFrom175.actual_136_A_all_fitted_from175 Q H XY Y1 W F
  have XR : x≤(0.175:ℝ) := (lt_of_not_ge H).le
  by_cases T : (0.94:ℝ)≤y
  · refine FranklV22YZLateAllowance136Middle17To175AFullUpper.original_136_middle17to175_full_upper_A Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136Middle17To175AFullUpper.slabX,Rat.cast_ofScientific] using And.intro X XR
    · simpa only [Holds,FranklV22YZLateAllowance136Middle17To175AFullUpper.slabY,Rat.cast_one,Rat.cast_ofScientific] using And.intro T Y1
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.17).trans_le X, XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY, Y1⟩
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1, QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  exact FranklV22YZLateAllowance136AllSmallThrough94.actual_A_all_x_to_20_q_through94 Q X0.1
    (XR.trans (by norm_num)) QY (lt_of_not_ge T).le W F
#print axioms actual_136_A_all_fitted_from17

theorem actual_136_B_all_fitted_from17 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : (0.17:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases H : (0.175:ℝ)≤x
  · exact FranklV22YZLateS30BAllFittedFrom175.actual_136_B_all_fitted_from175 Q H XY Y1 W F
  have XR : x≤(0.175:ℝ) := (lt_of_not_ge H).le
  by_cases T : (0.94:ℝ)≤y
  · refine FranklV22YZLateAllowance136Middle17To175BFullUpper.original_136_middle17to175_full_upper_B Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136Middle17To175BFullUpper.slabX,Rat.cast_ofScientific] using And.intro X XR
    · simpa only [Holds,FranklV22YZLateAllowance136Middle17To175BFullUpper.slabY,Rat.cast_one,Rat.cast_ofScientific] using And.intro T Y1
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.17).trans_le X, XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY, Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1, QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  exact FranklV22YZLateAllowance136AllSmallThrough94.actual_B_all_x_to_20_q_through94 Q X0.1
    (XR.trans (by norm_num)) QY (lt_of_not_ge T).le W F
#print axioms actual_136_B_all_fitted_from17

end FranklV22YZLateS30BothAllFittedFrom17
