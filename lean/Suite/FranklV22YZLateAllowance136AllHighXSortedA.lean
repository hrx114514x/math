import Suite.FranklV22YZLateAllowance136WholeMiddleX66To76
import Suite.FranklV22YZLateAllowance136Wide66ToFittedQUpperOne
import Suite.FranklV22YZLateAllowance136Lower76To82Singletons
import Suite.FranklV22YZLateAllowance136LowerA76To82GapHigh
import Suite.FranklV22YZLateAllowance136NearDiagonalAClosedFull
import Suite.FranklV22YZLateAllowance136RightFitA875900
import Suite.FranklV22YZLateS30NearRight

namespace FranklV22YZLateAllowance136AllHighXSortedA
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_all_high_x_sorted {q x y w : ℝ}
    (Q : Holds qBandA q) (L : (0.66:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases High : (0.90:ℝ)≤y
  · apply FranklV22YZLateAllowance136Wide66ToFittedQUpperOne.actual_136_A_upper_66_to_fitted_q_to_one Q L XY _ W F
    norm_num [Holds,wholeUpperY,Rat.cast_ofScientific]
    constructor <;> linarith
  have Y90 : y≤(0.90:ℝ) := (lt_of_not_ge High).le
  have Q' := Q
  norm_num [Holds,qBandA,Rat.cast_ofScientific] at Q'
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith only [L],XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  obtain ⟨Xq,qY⟩ := actual_fitted_rate_between X0 Y0 Q0 XY W F
  by_cases M : x≤(0.76:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136WholeMiddleX66To76.actual_136_A_whole_middle_x66_to76 Q ?_ ?_ W F)
    · norm_num [Holds,FranklV22YZLateAllowance136WholeMiddleX66To76.wholeX,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136LowerAWholeLeftX.wholeY,Rat.cast_ofScientific]
      constructor <;> linarith [Q'.1]
  by_cases N : x≤(0.82:ℝ)
  · by_cases Ylow : y≤(0.875:ℝ)
    · apply FranklV22YZLateAllowance136Lower76To82Singletons.actual_136_A_lower_76_to82_unfitted _ _ W
      · norm_num [Holds,FranklV22YZLateAllowance136Lower76To82Singletons.xBand,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136NearDiagonal.nearYA,Rat.cast_ofScientific]
        constructor <;> linarith [Q'.1]
    · refine (by norm_num : (0:ℝ)<0.0001).trans
        (FranklV22YZLateAllowance136LowerA76To82GapHigh.actual_136_A_lower_76_to_82_gap_high Q ?_ ?_ W F)
      · norm_num [Holds,FranklV22YZLateAllowance136LowerA76To82GapHigh.xBand,Rat.cast_ofScientific]
        constructor <;> linarith
      · norm_num [Holds,FranklV22YZLateAllowance136LowerA76To82GapHigh.yBand,Rat.cast_ofScientific]
        constructor <;> linarith
  by_cases R : x≤(0.85:ℝ)
  · apply FranklV22YZLateAllowance136NearDiagonalAClosedFull.original_136_A_near_diagonal_closed_full Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136NearDiagonal.nearX,Rat.cast_ofScientific]
      constructor <;> linarith
    · norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAClosedFull.wholeY,Rat.cast_ofScientific]
      constructor <;> linarith [Q'.1]
  by_cases Ylow : y≤(0.875:ℝ)
  · apply FranklV22YZLateS30NearRight.actual_right_near_A _ _ W
    · constructor <;> linarith [Q'.2]
    · constructor <;> linarith [Q'.1]
  · apply FranklV22YZLateAllowance136RightFitA875900.original_136_A_right_fit_mid875900 Q _ _ W F
    · norm_num [Holds,FranklV22YZLateAllowance136RightFitA875900.upperX,Rat.cast_ofScientific]
      constructor <;> linarith [Q'.2]
    · norm_num [Holds,FranklV22YZLateAllowance136RightFitA875900.upperY,Rat.cast_ofScientific]
      constructor <;> linarith
#print axioms actual_136_A_all_high_x_sorted

end FranklV22YZLateAllowance136AllHighXSortedA
