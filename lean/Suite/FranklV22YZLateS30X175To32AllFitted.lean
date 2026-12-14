import Suite.FranklV22YZLateAllowance136LowX16To18LowerTo90
import Suite.FranklV22YZLateAllowance136Middle175To18FullUpper
import Suite.FranklV22YZLateS30X18To32AllFitted
import Suite.FranklV22YZLateAllowance136Central08ToQ

namespace FranklV22YZLateS30X175To32AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x175to32_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.175:ℝ) 0.32) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.175).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  by_cases H : (0.18:ℝ)≤x
  · exact FranklV22YZLateS30X18To32AllFitted.actual_136_A_x18to32_all_fitted Q ⟨H,X.2⟩ XY Y1 W F
  have XR : x≤(0.18:ℝ) := (lt_of_not_ge H).le
  by_cases T : (0.94:ℝ)≤y
  · refine FranklV22YZLateAllowance136Middle175To18FullUpper.original_136_middle175to18_full_upper_A Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136Middle175To18FullUpper.slabX,Rat.cast_ofScientific] using And.intro X.1 XR
    · simpa only [Holds,FranklV22YZLateAllowance136Middle175To18FullUpper.slabY,Rat.cast_one,Rat.cast_ofScientific] using And.intro T Y1
  by_cases M : (0.90:ℝ)≤y
  · exact FranklV22YZLateAllowance136Central08ToQ.actual_136_A_central_08_to_fitted_q Q
      ((by norm_num : (0.08:ℝ)≤0.175).trans X.1) XY ⟨M,(lt_of_not_ge T).le⟩ W F
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have Ylo := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  refine (by norm_num : (0:ℝ)<0.0005).trans
    (FranklV22YZLateAllowance136LowX16To18LowerTo90.actual_136_A_low16to18_lower_through90 Q ?_ ?_ W F)
  · simpa only [Holds,FranklV22YZLateAllowance136LowX16To18LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific]
      using And.intro ((by norm_num : (0.16:ℝ)≤0.175).trans X.1) XR
  · simpa only [Holds,FranklV22YZLateAllowance136LowX16To18LowerTo90.throughY,Rat.cast_ofScientific]
      using And.intro Ylo (lt_of_not_ge M).le
#print axioms actual_136_A_x175to32_all_fitted

theorem actual_136_B_x175to32_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.175:ℝ) 0.32) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.175).trans_le X.1,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  by_cases H : (0.18:ℝ)≤x
  · exact FranklV22YZLateS30X18To32AllFitted.actual_136_B_x18to32_all_fitted Q ⟨H,X.2⟩ XY Y1 W F
  have XR : x≤(0.18:ℝ) := (lt_of_not_ge H).le
  by_cases T : (0.94:ℝ)≤y
  · refine FranklV22YZLateAllowance136Middle175To18FullUpper.original_136_middle175to18_full_upper_B Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136Middle175To18FullUpper.slabX,Rat.cast_ofScientific] using And.intro X.1 XR
    · simpa only [Holds,FranklV22YZLateAllowance136Middle175To18FullUpper.slabY,Rat.cast_one,Rat.cast_ofScientific] using And.intro T Y1
  by_cases M : (0.90:ℝ)≤y
  · exact FranklV22YZLateAllowance136Central08ToQ.actual_136_B_central_08_to_fitted_q Q
      ((by norm_num : (0.08:ℝ)≤0.175).trans X.1) XY ⟨M,(lt_of_not_ge T).le⟩ W F
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have Ylo := QB.1.trans (actual_fitted_rate_between X0 Y0 Q0 XY W F).2
  refine (by norm_num : (0:ℝ)<0.0005).trans
    (FranklV22YZLateAllowance136LowX16To18LowerTo90.actual_136_B_low16to18_lower_through90 Q ?_ ?_ W F)
  · simpa only [Holds,FranklV22YZLateAllowance136LowX16To18LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific]
      using And.intro ((by norm_num : (0.16:ℝ)≤0.175).trans X.1) XR
  · simpa only [Holds,FranklV22YZLateAllowance136LowX16To18LowerTo90.throughY,Rat.cast_ofScientific]
      using And.intro Ylo (lt_of_not_ge M).le
#print axioms actual_136_B_x175to32_all_fitted
end FranklV22YZLateS30X175To32AllFitted
