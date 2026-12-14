import Suite.FranklV22YZLateAllowance136WideUpperTo999
import Suite.FranklV22YZLateAllowance136FastRightIncreasedTop
import Suite.FranklV22YZLateAllowance136ClosedTopMiddle

namespace FranklV22YZLateAllowance136WideUpperToOne
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideCentral (wideX)
open FranklV22YZLateAllowance136WideUpperTo999 (wideY actual_136_A_wide_upper_to_999 actual_136_B_wide_upper_to_999)
open FranklV22YZLateAllowance136ActualMiddleCompact (midX)
open FranklV22YZLateAllowance136UpperIncreasingNumerics (topY)
open FranklV22YZLateAllowance136FastRightIncreasedTop (actual_136_right_top_A actual_136_right_top_B)
open FranklV22YZLateAllowance136ClosedTopMiddle (actual_profileA_upper_middle_collar actual_profileB_upper_middle_collar)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeUpperY : QInterval := ⟨0.90,1⟩

private theorem split_y {y : ℝ} (Y : Holds wholeUpperY y) : Holds wideY y ∨ Holds topY y := by
  have E : (0.90:ℝ)≤y ∧ y≤(1:ℝ) := by
    simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using Y
  by_cases h : y≤(0.999:ℝ)
  · left
    simpa only [Holds,wideY,Rat.cast_ofScientific] using And.intro E.1 h
  · right
    simpa only [Holds,topY,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge h).le E.2

private theorem split_x {x : ℝ} (X : Holds wideX x) :
    Holds midX x ∨ Holds FranklV22YZLateAllowance136FastRightUpperStrip.midX x := by
  have E : (0.66:ℝ)≤x ∧ x≤(0.82:ℝ) := by
    simpa only [Holds,wideX,Rat.cast_ofScientific] using X
  by_cases h : x≤(0.72:ℝ)
  · left
    simpa only [Holds,midX,Rat.cast_ofScientific] using And.intro E.1 h
  · right
    simpa only [Holds,FranklV22YZLateAllowance136FastRightUpperStrip.midX,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge h).le E.2

theorem actual_136_A_wide_upper_to_one {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wideX x) (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  rcases split_y Y with L|T
  · exact actual_136_A_wide_upper_to_999 Q X L W Fit
  · rcases split_x X with L|R
    · exact (by norm_num : (0.0005:ℝ)<0.002).trans (actual_profileA_upper_middle_collar Q L T Fit)
    · exact actual_136_right_top_A Q R T Fit

theorem actual_136_B_wide_upper_to_one {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wideX x) (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair profileB x y w := by
  rcases split_y Y with L|T
  · exact actual_136_B_wide_upper_to_999 Q X L W Fit
  · rcases split_x X with L|R
    · exact (by norm_num : (0.001:ℝ)<0.002).trans (actual_profileB_upper_middle_collar Q L T Fit)
    · exact actual_136_right_top_B Q R T Fit

#print axioms actual_136_A_wide_upper_to_one
#print axioms actual_136_B_wide_upper_to_one
end FranklV22YZLateAllowance136WideUpperToOne
