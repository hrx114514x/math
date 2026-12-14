import Suite.FranklV22YZLateAllowance136Inner13520
import Suite.FranklV22YZLateS30SmallMid
import Suite.FranklV22YZLateAllowance136Central20ToQ

namespace FranklV22YZLateAllowance136Central08ToQ
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_central_08_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandA q) (X : (0.08:ℝ)≤x) (XY : x≤y)
    (Y : y∈Icc (0.90:ℝ) 0.94)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases H : (0.20:ℝ)≤x
  · apply FranklV22YZLateAllowance136Central20ToQ.actual_136_A_central_20_to_fitted_q Q H XY _ W F
    simpa only [Holds,FranklV22YZLateAllowance136MiddleFast.Yband,Rat.cast_ofScientific] using Y
  by_cases M : (0.135:ℝ)≤x
  · refine (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136Inner13520.actual_profileA_inner13520 Q ?_ ?_ W F)
    · simpa only [Holds,FranklV22YZLateAllowance136Inner13520.X,Rat.cast_ofScientific] using And.intro M (lt_of_not_ge H).le
    · simpa only [Holds,FranklV22YZLateAllowance136Inner13520.Y,Rat.cast_ofScientific] using Y
  · exact FranklV22YZLateS30SmallMid.actual_small_mid_A_all
      ⟨X,(lt_of_not_ge M).le⟩ Y Q W F
#print axioms actual_136_A_central_08_to_fitted_q

theorem actual_136_B_central_08_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandB q) (X : (0.08:ℝ)≤x) (XY : x≤y)
    (Y : y∈Icc (0.90:ℝ) 0.94)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases H : (0.20:ℝ)≤x
  · apply FranklV22YZLateAllowance136Central20ToQ.actual_136_B_central_20_to_fitted_q Q H XY _ W F
    simpa only [Holds,FranklV22YZLateAllowance136MiddleFast.Yband,Rat.cast_ofScientific] using Y
  by_cases M : (0.135:ℝ)≤x
  · refine (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136Inner13520.actual_profileB_inner13520 Q ?_ ?_ W F)
    · simpa only [Holds,FranklV22YZLateAllowance136Inner13520.X,Rat.cast_ofScientific] using And.intro M (lt_of_not_ge H).le
    · simpa only [Holds,FranklV22YZLateAllowance136Inner13520.Y,Rat.cast_ofScientific] using Y
  · exact FranklV22YZLateS30SmallMid.actual_small_mid_B_all
      ⟨X,(lt_of_not_ge M).le⟩ Y Q W F
#print axioms actual_136_B_central_08_to_fitted_q
end FranklV22YZLateAllowance136Central08ToQ
