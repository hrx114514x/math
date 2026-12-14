import Suite.FranklV22YZLateAllowance136LowerBRightFirstSeamBox
import Suite.FranklV22YZLateAllowance136LowerBRightSecondSeamBox

namespace FranklV22YZLateAllowance136LowerBRightSeamSlab
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateAllowance136LowerBRightFirstSeamBox (xBand yBand actual_136_B_lower_right_first_seam_box)
open FranklV22YZLateAllowance136LowerBRightSecondSeamBox (actual_136_B_lower_right_second_seam_box)
open FranklV22YZEarlyTangent (A0)

def fullY : QInterval := ⟨0.88,0.90⟩

theorem actual_136_B_lower_right_seam_slab {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : Holds fullY y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have R : (0.88:ℝ)≤y ∧ y≤(0.90:ℝ) := by
    simpa only [Holds,fullY,Rat.cast_ofScientific] using Y
  by_cases L : y≤(0.89:ℝ)
  · refine actual_136_B_lower_right_first_seam_box Q X ?_ W FIT
    simpa only [Holds,yBand,Rat.cast_ofScientific] using And.intro R.1 L
  · refine actual_136_B_lower_right_second_seam_box Q X ?_ W FIT
    simpa only [Holds,FranklV22YZLateAllowance136LowerBRightSecondSeamBox.yBand,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge L).le R.2

#print axioms actual_136_B_lower_right_seam_slab
end FranklV22YZLateAllowance136LowerBRightSeamSlab
