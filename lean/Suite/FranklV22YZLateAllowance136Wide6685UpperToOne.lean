import Suite.FranklV22YZLateAllowance136WideUpperToOne
import Suite.FranklV22YZLateAllowance136NearDiagonalAClosedFull
import Suite.FranklV22YZLateAllowance136NearDiagonalBClosedFull

namespace FranklV22YZLateAllowance136Wide6685UpperToOne
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideCentral (wideX)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY actual_136_A_wide_upper_to_one actual_136_B_wide_upper_to_one)
open FranklV22YZLateAllowance136NearDiagonal (nearX)
open FranklV22YZLateAllowance136NearDiagonalAClosedFull (original_136_A_near_diagonal_closed_full)
open FranklV22YZLateAllowance136NearDiagonalBClosedFull (original_136_B_near_diagonal_closed_full)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeX : QInterval := ⟨0.66,0.85⟩

private theorem split_x {x : ℝ} (X : Holds wholeX x) : Holds wideX x ∨ Holds nearX x := by
  have H : (0.66:ℝ)≤x ∧ x≤(0.85:ℝ) := by
    simpa only [Holds,wholeX,Rat.cast_ofScientific] using X
  by_cases L : x≤(0.82:ℝ)
  · left
    simpa only [Holds,wideX,Rat.cast_ofScientific] using And.intro H.1 L
  · right
    simpa only [Holds,nearX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le H.2

theorem actual_136_A_upper_66_85_to_one {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wholeX x) (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileA x y w := by
  rcases split_x X with L|R
  · exact (by norm_num : (0:ℝ)<0.0005).trans (actual_136_A_wide_upper_to_one Q L Y W Fit)
  · have H := Y
    norm_num [Holds,wholeUpperY,Rat.cast_ofScientific] at H
    apply original_136_A_near_diagonal_closed_full Q R _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAClosedFull.wholeY,Rat.cast_ofScientific]
    exact ⟨by linarith [H.1],H.2⟩

theorem actual_136_B_upper_66_85_to_one {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wholeX x) (Y : Holds wholeUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileB x y w := by
  rcases split_x X with L|R
  · exact (by norm_num : (0:ℝ)<0.001).trans (actual_136_B_wide_upper_to_one Q L Y W Fit)
  · have H := Y
    norm_num [Holds,wholeUpperY,Rat.cast_ofScientific] at H
    apply original_136_B_near_diagonal_closed_full Q R _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalBClosedFull.wholeY,Rat.cast_ofScientific]
    exact ⟨by linarith [H.1],H.2⟩

#print axioms actual_136_A_upper_66_85_to_one
#print axioms actual_136_B_upper_66_85_to_one
end FranklV22YZLateAllowance136Wide6685UpperToOne
