import Suite.FranklV22YZLateAllowance136MiddleFast
import Suite.FranklV22YZLateAllowance136FastUpperMiddleStrip
import Suite.FranklV22YZLateAllowance136ClosedTopMiddle

namespace FranklV22YZLateAllowance136UpperSliceToOne
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Xband Yband actual_136_midA_fast actual_136_midB_fast)
open FranklV22YZLateAllowance136FastUpperMiddleStrip (aboveY actual_136_upper_midA actual_136_upper_midB)
open FranklV22YZLateAllowance136UpperIncreasingNumerics (topY)
open FranklV22YZLateAllowance136ClosedTopMiddle (actual_profileA_upper_middle_collar actual_profileB_upper_middle_collar)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def upperY : QInterval := ⟨0.90,1⟩

private theorem three_upper_rate_boxes {y : ℝ} (Y : Holds upperY y) :
    Holds Yband y ∨ Holds aboveY y ∨ Holds topY y := by
  have YY : (0.90:ℝ) ≤ y ∧ y ≤ (1:ℝ) := by
    simpa only [Holds,upperY,Rat.cast_ofScientific,Rat.cast_one] using Y
  by_cases M : y ≤ (0.94:ℝ)
  · left
    simpa only [Holds,Yband,Rat.cast_ofScientific] using And.intro YY.1 M
  by_cases H : y ≤ (0.999:ℝ)
  · right; left
    simpa only [Holds,aboveY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le H
  · right; right
    simpa only [Holds,topY,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge H).le YY.2

theorem actual_136_A_upper_slice_to_one {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds Xband x) (Y : Holds upperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  rcases three_upper_rate_boxes Y with M|H|T
  · exact (by norm_num : (0.0005:ℝ)<0.0015).trans (actual_136_midA_fast Q X M W Fit)
  · exact actual_136_upper_midA Q X H W Fit
  · exact (by norm_num : (0.0005:ℝ)<0.002).trans (actual_profileA_upper_middle_collar Q X T Fit)

theorem actual_136_B_upper_slice_to_one {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds Xband x) (Y : Holds upperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair profileB x y w := by
  rcases three_upper_rate_boxes Y with M|H|T
  · exact (by norm_num : (0.001:ℝ)<0.003).trans (actual_136_midB_fast Q X M W Fit)
  · exact actual_136_upper_midB Q X H W Fit
  · exact (by norm_num : (0.001:ℝ)<0.002).trans (actual_profileB_upper_middle_collar Q X T Fit)

#print axioms actual_136_A_upper_slice_to_one
#print axioms actual_136_B_upper_slice_to_one
end FranklV22YZLateAllowance136UpperSliceToOne
