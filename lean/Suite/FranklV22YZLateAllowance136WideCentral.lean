import Suite.FranklV22YZLateAllowance136MiddleFast
import Suite.FranklV22YZLateAllowance136FastRightMiddleStrip

namespace FranklV22YZLateAllowance136WideCentral
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Xband Yband actual_136_midA_fast actual_136_midB_fast)
open FranklV22YZLateAllowance136FastRightMiddleStrip (midX aboveY actual_136_right_midA actual_136_right_midB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wideX : QInterval := ⟨0.66,0.82⟩

private theorem rate_split {x : ℝ} (X : Holds wideX x) : Holds Xband x ∨ Holds midX x := by
  have X' : (0.66:ℝ)≤x ∧ x≤(0.82:ℝ) := by
    simpa only [Holds,wideX,Rat.cast_ofScientific] using X
  by_cases A : x≤(0.72:ℝ)
  · left
    simpa only [Holds,Xband,Rat.cast_ofScientific] using And.intro X'.1 A
  · right
    simpa only [Holds,midX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge A).le X'.2

theorem actual_136_A_wide_central {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wideX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  rcases rate_split X with L|R
  · exact (by norm_num : (0.0005:ℝ)<0.0015).trans (actual_136_midA_fast Q L Y W Fit)
  · exact actual_136_right_midA Q R Y W Fit

theorem actual_136_B_wide_central {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wideX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair profileB x y w := by
  rcases rate_split X with L|R
  · exact (by norm_num : (0.001:ℝ)<0.003).trans (actual_136_midB_fast Q L Y W Fit)
  · exact actual_136_right_midB Q R Y W Fit

#print axioms actual_136_A_wide_central
#print axioms actual_136_B_wide_central
end FranklV22YZLateAllowance136WideCentral
