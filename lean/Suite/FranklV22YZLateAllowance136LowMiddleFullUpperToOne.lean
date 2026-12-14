import Suite.FranklV22YZLateAllowance136FastLowMidInterior
import Suite.FranklV22YZLateAllowance136FastLowMidHighShoulder
import Suite.FranklV22YZLateAllowance136UltraLowMiddleClosedTop

namespace FranklV22YZLateAllowance136LowMiddleFullUpperToOne
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136FastLowMidInterior
  (midX aboveY actual_136_low_mid_interiorA actual_136_low_mid_interiorB)
open FranklV22YZLateAllowance136FastLowMidHighShoulder
  (actual_136_low_mid_high_shoulderA actual_136_low_mid_high_shoulderB)
open FranklV22YZLateAllowance136UltraLowMiddleClosedTop
  (actual_profileA_low_mid_entire_top_collar actual_profileB_low_mid_entire_top_collar)
open FranklV22YZLateAllowance136UltraHighDecreasing (ultraHighEdge)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def allUpperY : QInterval := ⟨0.90,1⟩

private theorem three_ys {y : ℝ} (Y : Holds allUpperY y) :
    Holds aboveY y ∨ Holds FranklV22YZLateAllowance136FastLowMidHighShoulder.aboveY y ∨
      Holds ultraHighEdge y := by
  have H : (0.90:ℝ)≤y ∧ y≤(1:ℝ) := by
    simpa only [Holds,allUpperY,Rat.cast_ofScientific,Rat.cast_one] using Y
  by_cases L : y≤(0.999:ℝ)
  · left
    simpa only [Holds,aboveY,Rat.cast_ofScientific] using And.intro H.1 L
  by_cases M : y≤(0.9999:ℝ)
  · right; left
    simpa only [Holds,FranklV22YZLateAllowance136FastLowMidHighShoulder.aboveY,
      Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le M
  · right; right
    simpa only [Holds,ultraHighEdge,Rat.cast_ofScientific,Rat.cast_one] using
      And.intro (lt_of_not_ge M).le H.2

theorem actual_136_A_low_mid_full_upper_to_one {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds midX x) (Y : Holds allUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  rcases three_ys Y with L|M|T
  · exact actual_136_low_mid_interiorA Q X L W Fit
  · exact actual_136_low_mid_high_shoulderA Q X M W Fit
  · exact actual_profileA_low_mid_entire_top_collar Q X T Fit

theorem actual_136_B_low_mid_full_upper_to_one {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds midX x) (Y : Holds allUpperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  rcases three_ys Y with L|M|T
  · exact actual_136_low_mid_interiorB Q X L W Fit
  · exact actual_136_low_mid_high_shoulderB Q X M W Fit
  · exact actual_profileB_low_mid_entire_top_collar Q X T Fit

#print axioms actual_136_A_low_mid_full_upper_to_one
#print axioms actual_136_B_low_mid_full_upper_to_one
end FranklV22YZLateAllowance136LowMiddleFullUpperToOne
