import Suite.FranklV22YZLateAllowance136LowerA50To58ClippedLow
import Suite.FranklV22YZLateAllowance136LowerA58To66ClippedLow
import Suite.FranklV22YZLateAllowance136LowerB50To58ClippedLow
import Suite.FranklV22YZLateAllowance136LowerB58To66ClippedLow

namespace FranklV22YZLateAllowance136Lower5066To88
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_lower5066_to88 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.50:ℝ) 0.66)
    (Y : y∈Icc q (0.88:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  have R : (0.85:ℝ)≤q := by
    simpa only [qBandA,Rat.cast_ofScientific] using Q.1
  have V : (0.85:ℝ)≤y := R.trans Y.1
  by_cases A : x≤(0.58:ℝ)
  · apply FranklV22YZLateAllowance136LowerA50To58ClippedLow.actual_136_A_lower_50_to_58_clipped_low Q _ _ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowerA50To58ClippedLow.xBand,Rat.cast_ofScientific] using And.intro X.1 A
    · simpa only [Holds,FranklV22YZLateAllowance136LowerA50To58ClippedLow.yLo,Rat.cast_ofScientific] using And.intro V Y.2
  · apply FranklV22YZLateAllowance136LowerA58To66ClippedLow.actual_136_A_lower_58_to_66_clipped_low Q _ _ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowerA58To66ClippedLow.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge A).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136LowerA58To66ClippedLow.yLo,Rat.cast_ofScientific] using And.intro V Y.2
#print axioms actual_136_A_lower5066_to88

theorem actual_136_B_lower5066_to88 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.50:ℝ) 0.66)
    (Y : y∈Icc q (0.88:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have R : (0.856:ℝ)≤q := by
    simpa only [qBandB,Rat.cast_ofScientific] using Q.1
  have V : (0.856:ℝ)≤y := R.trans Y.1
  by_cases A : x≤(0.58:ℝ)
  · apply FranklV22YZLateAllowance136LowerB50To58ClippedLow.actual_136_B_lower_50_to_58_clipped_low Q _ _ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowerB50To58ClippedLow.xBand,Rat.cast_ofScientific] using And.intro X.1 A
    · simpa only [Holds,FranklV22YZLateAllowance136LowerB50To58ClippedLow.yLo,Rat.cast_ofScientific] using And.intro V Y.2
  · apply FranklV22YZLateAllowance136LowerB58To66ClippedLow.actual_136_B_lower_58_to_66_clipped_low Q _ _ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowerB58To66ClippedLow.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge A).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136LowerB58To66ClippedLow.yLo,Rat.cast_ofScientific] using And.intro V Y.2
#print axioms actual_136_B_lower5066_to88
end FranklV22YZLateAllowance136Lower5066To88
