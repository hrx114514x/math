import Suite.FranklV22YZLateAllowance136Central20ToQ
import Suite.FranklV22YZLateAllowance136Wide66ToFittedQUpperOne
import Suite.FranklV22YZLateAllowance136CachedMid4050Top
import Suite.FranklV22YZLateAllowance136FastCentralLeftUpperStrip
import Suite.FranklV22YZLateAllowance136FastCentralLeftIncreasedTop
import Suite.FranklV22YZLateAllowance136Middle40To50AUpper999Low
import Suite.FranklV22YZLateAllowance136Middle40To50AUpper999High

namespace FranklV22YZLateAllowance136Upper40ToFittedQA
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_upper_40_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandA q) (L : (0.40:ℝ)≤x) (XY : x≤y)
    (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have YY := Y
  norm_num [Holds,wholeUpperY,Rat.cast_ofScientific] at YY
  by_cases Low : y≤(0.94:ℝ)
  · apply FranklV22YZLateAllowance136Central20ToQ.actual_136_A_central_20_to_fitted_q Q _ XY _ W F
    · linarith only [L]
    · norm_num [Holds,FranklV22YZLateAllowance136MiddleFast.Yband,Rat.cast_ofScientific]
      constructor <;> linarith
  have Ylo : (0.94:ℝ)≤y := (lt_of_not_ge Low).le
  by_cases Hi : (0.66:ℝ)≤x
  · exact FranklV22YZLateAllowance136Wide66ToFittedQUpperOne.actual_136_A_upper_66_to_fitted_q_to_one Q Hi XY Y W F
  by_cases B : x≤(0.50:ℝ)
  · by_cases Mid : y≤(0.98:ℝ)
    · apply FranklV22YZLateAllowance136Middle40To50AUpper999Low.original_136_A_middle40to50_upper999_low Q _ _ W F
      · norm_num [Holds,FranklV22YZLateAllowance136Middle40To50AUpper999Low.upperX,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136Middle40To50AUpper999Low.upperY,Rat.cast_ofScientific]
        constructor <;> linarith
    by_cases Up : y≤(0.999:ℝ)
    · apply FranklV22YZLateAllowance136Middle40To50AUpper999High.original_136_A_middle40to50_upper999_high Q _ _ W F
      · norm_num [Holds,FranklV22YZLateAllowance136Middle40To50AUpper999High.upperX,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136Middle40To50AUpper999High.upperY,Rat.cast_ofScientific]
        constructor <;> linarith
    · refine (by norm_num : (0:ℝ)<0.0001).trans
        (FranklV22YZLateAllowance136CachedMid4050Top.actual_136_mid4050_topA Q ?_ ?_ W F)
      · norm_num [Holds,FranklV22YZLateAllowance136CachedMid4050Top.midX,FranklV22YZLateAllowance136CachedMid4050TopSound.midX,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136CachedMid4050Top.aboveY,FranklV22YZLateAllowance136CachedMid4050TopSound.aboveY,Rat.cast_ofScientific]
        constructor <;> linarith
  · have X : Holds FranklV22YZLateAllowance136FastCentralLeftUpperStrip.midX x := by
      norm_num [Holds,FranklV22YZLateAllowance136FastCentralLeftUpperStrip.midX,Rat.cast_ofScientific]
      constructor <;> linarith
    by_cases Top : y≤(0.999:ℝ)
    · refine (by norm_num : (0:ℝ)<0.0005).trans
        (FranklV22YZLateAllowance136FastCentralLeftUpperStrip.actual_136_central_left_upperA Q X ?_ W F)
      norm_num [Holds,FranklV22YZLateAllowance136FastCentralLeftUpperStrip.aboveY,Rat.cast_ofScientific]
      constructor <;> linarith
    · refine (by norm_num : (0:ℝ)<0.0005).trans
        (FranklV22YZLateAllowance136FastCentralLeftIncreasedTop.actual_136_central_left_top_A Q X ?_ F)
      norm_num [Holds,FranklV22YZLateAllowance136UpperIncreasingNumerics.topY,Rat.cast_ofScientific]
      constructor <;> linarith
#print axioms actual_136_A_upper_40_to_fitted_q

end FranklV22YZLateAllowance136Upper40ToFittedQA
