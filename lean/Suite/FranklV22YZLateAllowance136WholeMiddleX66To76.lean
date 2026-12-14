import Suite.FranklV22YZLateAllowance136WholeMiddleX66To72
import Suite.FranklV22YZLateAllowance136WideUpperToOne
import Suite.FranklV22YZLateAllowance136LowerA72To76ClippedLow
import Suite.FranklV22YZLateAllowance136LowerA72To76At88
import Suite.FranklV22YZLateAllowance136LowerA72To76At89
import Suite.FranklV22YZLateAllowance136LowerB72To76ClippedLow
import Suite.FranklV22YZLateAllowance136LowerB72To76At88
import Suite.FranklV22YZLateAllowance136LowerB72To76At89

namespace FranklV22YZLateAllowance136WholeMiddleX66To76
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeX : QInterval := ⟨0.66,0.76⟩

theorem actual_136_A_whole_middle_x66_to76 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wholeX x)
    (Y : Holds FranklV22YZLateAllowance136LowerAWholeLeftX.wholeY y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  have X' := X
  have Y' := Y
  norm_num [Holds,wholeX,Rat.cast_ofScientific] at X'
  norm_num [Holds,FranklV22YZLateAllowance136LowerAWholeLeftX.wholeY,Rat.cast_ofScientific] at Y'
  by_cases U : x≤(0.72:ℝ)
  · refine FranklV22YZLateAllowance136WholeMiddleX66To72.actual_136_A_whole_middle_x66_to72 Q ?_ Y W F
    norm_num [Holds,FranklV22YZLateAllowance136MiddleFast.Xband,Rat.cast_ofScientific]
    constructor <;> linarith
  have Xlow : (0.72:ℝ)≤x := (lt_of_not_ge U).le
  by_cases L : y≤(0.88:ℝ)
  · apply FranklV22YZLateAllowance136LowerA72To76ClippedLow.actual_136_A_lower_72_to_76_clipped_low Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136LowerA72To76ClippedLow.xBand,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerA72To76ClippedLow.yLo,Rat.cast_ofScientific]
      constructor <;> linarith
  by_cases M : y≤(0.89:ℝ)
  · apply FranklV22YZLateAllowance136LowerA72To76At88.actual_136_A_lower_72_to_76_at_88 Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136LowerA72To76At88.xBand,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerA72To76At88.yBand,Rat.cast_ofScientific]
      constructor <;> linarith
  by_cases H : y≤(0.90:ℝ)
  · apply FranklV22YZLateAllowance136LowerA72To76At89.actual_136_A_lower_72_to_76_at_89 Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136LowerA72To76At89.xBand,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerA72To76At89.yBand,Rat.cast_ofScientific]
      constructor <;> linarith
  · refine (by norm_num : (0.0001:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136WideUpperToOne.actual_136_A_wide_upper_to_one Q ?_ ?_ W F)
    · norm_num [Holds,FranklV22YZLateAllowance136WideCentral.wideX,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136WideUpperToOne.wholeUpperY,Rat.cast_ofScientific]
      constructor <;> linarith
#print axioms actual_136_A_whole_middle_x66_to76

theorem actual_136_B_whole_middle_x66_to76 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wholeX x)
    (Y : Holds FranklV22YZLateAllowance136LowerBWholeLeftX.wholeY y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have X' := X
  have Y' := Y
  norm_num [Holds,wholeX,Rat.cast_ofScientific] at X'
  norm_num [Holds,FranklV22YZLateAllowance136LowerBWholeLeftX.wholeY,Rat.cast_ofScientific] at Y'
  by_cases U : x≤(0.72:ℝ)
  · refine FranklV22YZLateAllowance136WholeMiddleX66To72.actual_136_B_whole_middle_x66_to72 Q ?_ Y W F
    norm_num [Holds,FranklV22YZLateAllowance136MiddleFast.Xband,Rat.cast_ofScientific]
    constructor <;> linarith
  have Xlow : (0.72:ℝ)≤x := (lt_of_not_ge U).le
  by_cases L : y≤(0.88:ℝ)
  · apply FranklV22YZLateAllowance136LowerB72To76ClippedLow.actual_136_B_lower_72_to_76_clipped_low Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136LowerB72To76ClippedLow.xBand,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerB72To76ClippedLow.yLo,Rat.cast_ofScientific]
      constructor <;> linarith
  by_cases M : y≤(0.89:ℝ)
  · apply FranklV22YZLateAllowance136LowerB72To76At88.actual_136_B_lower_72_to_76_at_88 Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136LowerB72To76At88.xBand,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerB72To76At88.yBand,Rat.cast_ofScientific]
      constructor <;> linarith
  by_cases H : y≤(0.90:ℝ)
  · apply FranklV22YZLateAllowance136LowerB72To76At89.actual_136_B_lower_72_to_76_at_89 Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136LowerB72To76At89.xBand,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerB72To76At89.yBand,Rat.cast_ofScientific]
      constructor <;> linarith
  · refine (by norm_num : (0.0001:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136WideUpperToOne.actual_136_B_wide_upper_to_one Q ?_ ?_ W F)
    · norm_num [Holds,FranklV22YZLateAllowance136WideCentral.wideX,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136WideUpperToOne.wholeUpperY,Rat.cast_ofScientific]
      constructor <;> linarith
#print axioms actual_136_B_whole_middle_x66_to76
end FranklV22YZLateAllowance136WholeMiddleX66To76
