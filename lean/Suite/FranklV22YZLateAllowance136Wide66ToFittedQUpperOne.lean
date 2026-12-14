import Suite.FranklV22YZLateAllowance136Wide6685UpperToOne
import Suite.FranklV22YZLateAllowance136RightFitAUpper94
import Suite.FranklV22YZLateAllowance136RightFitBUpper94
import Suite.FranklV22YZLateAllowance136RightFitATopClosed
import Suite.FranklV22YZLateAllowance136RightFitBTopClosed

namespace FranklV22YZLateAllowance136Wide66ToFittedQUpperOne
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136Wide6685UpperToOne
  (wholeX actual_136_A_upper_66_85_to_one actual_136_B_upper_66_85_to_one)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateAllowance136RightFitAUpper94 (original_136_A_right_fit_upper94)
open FranklV22YZLateAllowance136RightFitBUpper94 (original_136_B_right_fit_upper94)
open FranklV22YZLateAllowance136RightFitAUpper999 (original_136_A_right_fit_upper999)
open FranklV22YZLateAllowance136RightFitBUpper999 (original_136_B_right_fit_upper999)
open FranklV22YZLateAllowance136RightFitATopClosed (original_136_right_fit_closed_top_A)
open FranklV22YZLateAllowance136RightFitBTopClosed (original_136_right_fit_closed_top_B)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

private theorem y_range {y : ℝ} (Y : Holds wholeUpperY y) : (0.90:ℝ)≤y ∧ y≤1 := by
  simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using Y

theorem actual_136_A_upper_66_to_fitted_q_to_one {q x y w : ℝ}
    (Q : Holds qBandA q) (L : (0.66:ℝ)≤x) (XY : x≤y) (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileA x y w := by
  have HY := y_range Y
  by_cases left : x≤(0.85:ℝ)
  · have X : Holds wholeX x := by
      simpa only [Holds,wholeX,Rat.cast_ofScientific] using And.intro L left
    exact actual_136_A_upper_66_85_to_one Q X Y W Fit
  have Q' : (0.85:ℝ)≤q ∧ q≤(0.85225:ℝ) := by
    simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith only [L],XY.trans HY.2⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [HY.1],HY.2⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have XQ := (actual_fitted_rate_between X0 Y0 Q0 XY W Fit).1
  have X' : Holds FranklV22YZLateAllowance136RightFitAUpper94.upperX x := by
    simpa only [Holds,FranklV22YZLateAllowance136RightFitAUpper94.upperX,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge left).le (XQ.trans Q'.2)
  by_cases mid : y≤(0.94:ℝ)
  · refine original_136_A_right_fit_upper94 Q X' ?_ W Fit
    simpa only [Holds,FranklV22YZLateAllowance136RightFitAUpper94.upperY,Rat.cast_ofScientific] using
      And.intro HY.1 mid
  by_cases hi : y≤(0.999:ℝ)
  · refine original_136_A_right_fit_upper999 Q X' ?_ W Fit
    simpa only [Holds,FranklV22YZLateAllowance136RightFitAUpper999.upperY,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge mid).le hi
  · refine original_136_right_fit_closed_top_A Q X' ?_ W Fit
    simpa only [Holds,FranklV22YZLateAllowance136UpperIncreasingNumerics.topY,Rat.cast_ofScientific,Rat.cast_one] using
      And.intro (lt_of_not_ge hi).le HY.2

theorem actual_136_B_upper_66_to_fitted_q_to_one {q x y w : ℝ}
    (Q : Holds qBandB q) (L : (0.66:ℝ)≤x) (XY : x≤y) (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileB x y w := by
  have HY := y_range Y
  by_cases left : x≤(0.85:ℝ)
  · have X : Holds wholeX x := by
      simpa only [Holds,wholeX,Rat.cast_ofScientific] using And.intro L left
    exact actual_136_B_upper_66_85_to_one Q X Y W Fit
  have Q' : (0.856:ℝ)≤q ∧ q≤(0.8595:ℝ) := by
    simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith only [L],XY.trans HY.2⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [HY.1],HY.2⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have XQ := (actual_fitted_rate_between X0 Y0 Q0 XY W Fit).1
  have X' : Holds FranklV22YZLateAllowance136RightFitBUpper94.upperX x := by
    simpa only [Holds,FranklV22YZLateAllowance136RightFitBUpper94.upperX,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge left).le (XQ.trans Q'.2)
  by_cases mid : y≤(0.94:ℝ)
  · refine original_136_B_right_fit_upper94 Q X' ?_ W Fit
    simpa only [Holds,FranklV22YZLateAllowance136RightFitBUpper94.upperY,Rat.cast_ofScientific] using
      And.intro HY.1 mid
  by_cases hi : y≤(0.999:ℝ)
  · refine original_136_B_right_fit_upper999 Q X' ?_ W Fit
    simpa only [Holds,FranklV22YZLateAllowance136RightFitBUpper999.upperY,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge mid).le hi
  · refine original_136_right_fit_closed_top_B Q X' ?_ W Fit
    simpa only [Holds,FranklV22YZLateAllowance136UpperIncreasingNumerics.topY,Rat.cast_ofScientific,Rat.cast_one] using
      And.intro (lt_of_not_ge hi).le HY.2

#print axioms actual_136_A_upper_66_to_fitted_q_to_one
#print axioms actual_136_B_upper_66_to_fitted_q_to_one
end FranklV22YZLateAllowance136Wide66ToFittedQUpperOne
