import Suite.FranklV22YZLateAllowance136Upper40ToFittedQA
import Suite.FranklV22YZLateAllowance136LowMiddleFullUpperToOne
import Suite.FranklV22YZLateAllowance136FastLowRightInterior
import Suite.FranklV22YZLateAllowance136CachedLowRightTop

namespace FranklV22YZLateAllowance136Upper20ToFittedQA
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_upper_20_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandA q) (L : (0.20:ℝ)≤x) (XY : x≤y)
    (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have YY := Y
  norm_num [Holds,wholeUpperY,Rat.cast_ofScientific] at YY
  by_cases High : (0.40:ℝ)≤x
  · exact FranklV22YZLateAllowance136Upper40ToFittedQA.actual_136_A_upper_40_to_fitted_q Q High XY Y W F
  by_cases Left : x≤(0.32:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136LowMiddleFullUpperToOne.actual_136_A_low_mid_full_upper_to_one Q ?_ ?_ W F)
    · norm_num [Holds,FranklV22YZLateAllowance136FastLowMidInterior.midX,Rat.cast_ofScientific]
      constructor <;> linarith
    · exact Y
  · by_cases Top : y≤(0.999:ℝ)
    · refine (by norm_num : (0:ℝ)<0.002).trans
        (FranklV22YZLateAllowance136FastLowRightInterior.actual_136_low_right_interiorA Q ?_ ?_ W F)
      · norm_num [Holds,FranklV22YZLateAllowance136FastLowRightInterior.midX,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136FastLowRightInterior.aboveY,Rat.cast_ofScientific]
        constructor <;> linarith
    · refine (by norm_num : (0:ℝ)<0.0001).trans
        (FranklV22YZLateAllowance136CachedLowRightTop.actual_136_low_right_topA Q ?_ ?_ W F)
      · norm_num [Holds,FranklV22YZLateAllowance136CachedLowRightTop.midX,FranklV22YZLateAllowance136CachedLowRightTopSound.midX,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136CachedLowRightTop.aboveY,FranklV22YZLateAllowance136CachedLowRightTopSound.aboveY,Rat.cast_ofScientific]
        constructor <;> linarith
#print axioms actual_136_A_upper_20_to_fitted_q

end FranklV22YZLateAllowance136Upper20ToFittedQA
