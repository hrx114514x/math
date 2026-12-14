import Suite.FranklV22YZLateAllowance136WideCentral
import Suite.FranklV22YZLateAllowance136FastUpperMiddleStrip
import Suite.FranklV22YZLateAllowance136FastRightUpperStrip

namespace FranklV22YZLateAllowance136WideUpperTo999
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Yband)
open FranklV22YZLateAllowance136WideCentral (wideX actual_136_A_wide_central actual_136_B_wide_central)
open FranklV22YZLateAllowance136FastUpperMiddleStrip (midX aboveY actual_136_upper_midA actual_136_upper_midB)
open FranklV22YZLateAllowance136FastRightUpperStrip (actual_136_right_upperA actual_136_right_upperB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wideY : QInterval := ⟨0.90,0.999⟩

private theorem split_wide_y {y : ℝ} (Y : Holds wideY y) : Holds Yband y ∨ Holds aboveY y := by
  have E : (0.90:ℝ) ≤ y ∧ y ≤ (0.999:ℝ) := by
    simpa only [Holds,wideY,Rat.cast_ofScientific] using Y
  by_cases h : y≤(0.94:ℝ)
  · left
    simpa only [Holds,Yband,Rat.cast_ofScientific] using And.intro E.1 h
  · right
    simpa only [Holds,aboveY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge h).le E.2

private theorem split_wide_x {x : ℝ} (X : Holds wideX x) :
    Holds midX x ∨ Holds FranklV22YZLateAllowance136FastRightUpperStrip.midX x := by
  have E : (0.66:ℝ)≤x ∧ x≤(0.82:ℝ) := by
    simpa only [Holds,wideX,Rat.cast_ofScientific] using X
  by_cases h : x≤(0.72:ℝ)
  · left
    simpa only [Holds,midX,Rat.cast_ofScientific] using And.intro E.1 h
  · right
    simpa only [Holds,FranklV22YZLateAllowance136FastRightUpperStrip.midX,Rat.cast_ofScientific] using
      And.intro (lt_of_not_ge h).le E.2

theorem actual_136_A_wide_upper_to_999 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wideX x) (Y : Holds wideY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  rcases split_wide_y Y with L|U
  · exact actual_136_A_wide_central Q X L W Fit
  · rcases split_wide_x X with L|R
    · exact actual_136_upper_midA Q L U W Fit
    · exact actual_136_right_upperA Q R U W Fit

theorem actual_136_B_wide_upper_to_999 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wideX x) (Y : Holds wideY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair profileB x y w := by
  rcases split_wide_y Y with L|U
  · exact actual_136_B_wide_central Q X L W Fit
  · rcases split_wide_x X with L|R
    · exact actual_136_upper_midB Q L U W Fit
    · exact actual_136_right_upperB Q R U W Fit

#print axioms actual_136_A_wide_upper_to_999
#print axioms actual_136_B_wide_upper_to_999
end FranklV22YZLateAllowance136WideUpperTo999
