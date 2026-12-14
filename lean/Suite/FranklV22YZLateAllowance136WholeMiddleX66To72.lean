import Suite.FranklV22YZLateAllowance136LowerAWholeLeftX
import Suite.FranklV22YZLateAllowance136LowerAWholeRightX
import Suite.FranklV22YZLateAllowance136LowerBWholeLeftX
import Suite.FranklV22YZLateAllowance136LowerBWholeRightX

namespace FranklV22YZLateAllowance136WholeMiddleX66To72
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Xband)
open FranklV22YZLateAllowance136LowerAClippedLow (xBand)
open FranklV22YZLateAllowance136LowerAWholeLeftX (actual_136_A_whole_left_middle_x)
open FranklV22YZLateAllowance136LowerAWholeRightX (actual_136_A_whole_right_middle_x)
open FranklV22YZLateAllowance136LowerBWholeLeftX (actual_136_B_whole_left_middle_x)
open FranklV22YZLateAllowance136LowerBWholeRightX (actual_136_B_whole_right_middle_x)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

private theorem split_x {x : ℝ} (X : Holds Xband x) :
    Holds xBand x ∨ Holds FranklV22YZLateAllowance136LowerARightClippedLow.xBand x := by
  have H : (0.66:ℝ)≤x ∧ x≤(0.72:ℝ) := by
    simpa only [Holds,Xband,Rat.cast_ofScientific] using X
  by_cases L : x≤(0.69:ℝ)
  · left
    simpa only [Holds,xBand,Rat.cast_ofScientific] using And.intro H.1 L
  · right
    simpa only [Holds,FranklV22YZLateAllowance136LowerARightClippedLow.xBand,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge L).le H.2

theorem actual_136_A_whole_middle_x66_to72 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds Xband x)
    (Y : Holds FranklV22YZLateAllowance136LowerAWholeLeftX.wholeY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  rcases split_x X with L|R
  · exact actual_136_A_whole_left_middle_x Q L Y W FIT
  · exact actual_136_A_whole_right_middle_x Q R Y W FIT

theorem actual_136_B_whole_middle_x66_to72 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds Xband x)
    (Y : Holds FranklV22YZLateAllowance136LowerBWholeLeftX.wholeY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  rcases split_x X with L|R
  · exact actual_136_B_whole_left_middle_x Q L Y W FIT
  · exact actual_136_B_whole_right_middle_x Q R Y W FIT

#print axioms actual_136_A_whole_middle_x66_to72
#print axioms actual_136_B_whole_middle_x66_to72
end FranklV22YZLateAllowance136WholeMiddleX66To72
