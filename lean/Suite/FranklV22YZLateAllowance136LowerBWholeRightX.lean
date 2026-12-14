import Suite.FranklV22YZLateAllowance136LowerBRightClippedLow
import Suite.FranklV22YZLateAllowance136LowerBRightSeamSlab
import Suite.FranklV22YZLateAllowance136UpperSliceToOne

namespace FranklV22YZLateAllowance136LowerBWholeRightX
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136LowerBRightClippedLow (xBand yLo actual_136_B_lower_right_clipped_low)
open FranklV22YZLateAllowance136LowerBRightSeamSlab (fullY actual_136_B_lower_right_seam_slab)
open FranklV22YZLateAllowance136UpperSliceToOne (upperY actual_136_B_upper_slice_to_one)
open FranklV22YZLateAllowance136MiddleFast (Xband)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeY : QInterval := ⟨0.856,1⟩

theorem actual_136_B_whole_right_middle_x {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : Holds wholeY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have H : (0.856:ℝ)≤y ∧ y≤(1:ℝ) := by
    simpa only [Holds,wholeY,Rat.cast_ofScientific,Rat.cast_one] using Y
  by_cases lo : y≤(0.88:ℝ)
  · have Y' : Holds yLo y := by
      simpa only [Holds,yLo,Rat.cast_ofScientific] using And.intro H.1 lo
    exact actual_136_B_lower_right_clipped_low Q X Y' W FIT
  by_cases mid : y≤(0.90:ℝ)
  · have Y' : Holds fullY y := by
      simpa only [Holds,fullY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge lo).le mid
    exact actual_136_B_lower_right_seam_slab Q X Y' W FIT
  · have E : (0.69:ℝ)≤x ∧ x≤(0.72:ℝ) := by
      simpa only [Holds,xBand,Rat.cast_ofScientific] using X
    have X' : Holds Xband x := by
      simpa only [Holds,Xband,Rat.cast_ofScientific] using And.intro ((by norm_num : (0.66:ℝ)≤0.69).trans E.1) E.2
    have Y' : Holds upperY y := by
      simpa only [Holds,upperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge mid).le H.2
    exact (by norm_num : (0.0001:ℝ)<0.001).trans (actual_136_B_upper_slice_to_one Q X' Y' W FIT)

#print axioms actual_136_B_whole_right_middle_x
end FranklV22YZLateAllowance136LowerBWholeRightX
