import Suite.FranklV22YZLateAllowance136Lower5066To88
import Suite.FranklV22YZLateAllowance136LowerA50To58At88
import Suite.FranklV22YZLateAllowance136TightLowerA58To62At88
import Suite.FranklV22YZLateAllowance136TightLowerA62To66At88
import Suite.FranklV22YZLateAllowance136TightLowerB50To54At88
import Suite.FranklV22YZLateAllowance136TightLowerB54To58At88

namespace FranklV22YZLateAllowance136LowerMiddleTo89
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_lower_middle_through89 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.50:ℝ) 0.66)
    (Y : y∈Icc q (0.89:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  by_cases L : y≤(0.88:ℝ)
  · exact FranklV22YZLateAllowance136Lower5066To88.actual_136_A_lower5066_to88 Q
      ⟨X.1,X.2.trans (by norm_num)⟩ ⟨Y.1,L⟩ W F
  have L' : (0.88:ℝ)≤y := (lt_of_not_ge L).le
  by_cases H0 : x≤(0.58:ℝ)
  · refine FranklV22YZLateAllowance136LowerA50To58At88.actual_136_A_lower_50_to_58_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136LowerA50To58At88.xBand,Rat.cast_ofScientific] using And.intro X.1 H0
    · simpa only [Holds,FranklV22YZLateAllowance136LowerA50To58At88.yBand,Rat.cast_ofScientific] using And.intro L' Y.2
  by_cases H1 : x≤(0.62:ℝ)
  · refine FranklV22YZLateAllowance136TightLowerA58To62At88.actual_136_A_lower_58_to_62_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA58To62At88.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H0).le H1
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA58To62At88.yBand,Rat.cast_ofScientific] using And.intro L' Y.2
  · refine FranklV22YZLateAllowance136TightLowerA62To66At88.actual_136_A_lower_62_to_66_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA62To66At88.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H1).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerA62To66At88.yBand,Rat.cast_ofScientific] using And.intro L' Y.2
#print axioms actual_136_A_lower_middle_through89

theorem actual_136_B_lower_middle_through89 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.50:ℝ) 0.58)
    (Y : y∈Icc q (0.89:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  by_cases L : y≤(0.88:ℝ)
  · exact FranklV22YZLateAllowance136Lower5066To88.actual_136_B_lower5066_to88 Q
      ⟨X.1,X.2.trans (by norm_num)⟩ ⟨Y.1,L⟩ W F
  have L' : (0.88:ℝ)≤y := (lt_of_not_ge L).le
  by_cases H0 : x≤(0.54:ℝ)
  · refine FranklV22YZLateAllowance136TightLowerB50To54At88.actual_136_B_lower_50_to_54_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB50To54At88.xBand,Rat.cast_ofScientific] using And.intro X.1 H0
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB50To54At88.yBand,Rat.cast_ofScientific] using And.intro L' Y.2
  · refine FranklV22YZLateAllowance136TightLowerB54To58At88.actual_136_B_lower_54_to_58_at_88 Q ?_ ?_ W F
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB54To58At88.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H0).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136TightLowerB54To58At88.yBand,Rat.cast_ofScientific] using And.intro L' Y.2
#print axioms actual_136_B_lower_middle_through89
end FranklV22YZLateAllowance136LowerMiddleTo89
