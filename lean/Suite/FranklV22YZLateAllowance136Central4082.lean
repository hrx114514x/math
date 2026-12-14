import Suite.FranklV22YZLateAllowance136Inner4050
import Suite.FranklV22YZLateAllowance136Inner5066B
import Suite.FranklV22YZLateAllowance136WideCentral

namespace FranklV22YZLateAllowance136Central4082
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Yband)
open FranklV22YZLateAllowance136WideCentral (wideX actual_136_A_wide_central actual_136_B_wide_central)
open FranklV22YZLateAllowance136Inner4050 (actual_profileA_inner4050_paired_fast actual_profileB_inner4050_paired_fast)
open FranklV22YZLateAllowance136Inner5066 (actual_profileA_inner5066_paired_fast)
open FranklV22YZLateAllowance136Inner5066B (actual_profileB_inner5066_paired_fast)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeX : QInterval := ⟨0.40,0.82⟩

private theorem split_x {x : ℝ} (X : Holds wholeX x) :
    Holds FranklV22YZLateAllowance136Inner4050.lowerX x ∨
    Holds FranklV22YZLateAllowance136Inner5066.lowerX x ∨ Holds wideX x := by
  have H : (0.40:ℝ)≤x ∧ x≤(0.82:ℝ) := by
    simpa only [Holds,wholeX,Rat.cast_ofScientific] using X
  by_cases L : x≤(0.50:ℝ)
  · left
    simpa only [Holds,FranklV22YZLateAllowance136Inner4050.lowerX,Rat.cast_ofScientific] using
      And.intro H.1 L
  by_cases M : x≤(0.66:ℝ)
  · right; left
    simpa only [Holds,FranklV22YZLateAllowance136Inner5066.lowerX,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge L).le M
  · right; right
    simpa only [Holds,wideX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge M).le H.2

theorem actual_136_A_central_40_82 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wholeX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  rcases split_x X with L|M|R
  · exact actual_profileA_inner4050_paired_fast Q L Y W Fit
  · exact actual_profileA_inner5066_paired_fast Q M Y W Fit
  · exact (by norm_num : (0.0001:ℝ)<0.0005).trans (actual_136_A_wide_central Q R Y W Fit)

theorem actual_136_B_central_40_82 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wholeX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  rcases split_x X with L|M|R
  · exact actual_profileB_inner4050_paired_fast Q L Y W Fit
  · exact actual_profileB_inner5066_paired_fast Q M Y W Fit
  · exact (by norm_num : (0.0001:ℝ)<0.001).trans (actual_136_B_wide_central Q R Y W Fit)

#print axioms actual_136_A_central_40_82
#print axioms actual_136_B_central_40_82
end FranklV22YZLateAllowance136Central4082
