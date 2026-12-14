import Suite.FranklV22YZLateAllowance136Middle135To15BUpper999Y94To96
import Suite.FranklV22YZLateAllowance136Middle135To15BUpper999Y96To97
import Suite.FranklV22YZLateAllowance136Middle135To15BUpper999Y97To985
import Suite.FranklV22YZLateAllowance136Middle135To15BUpper999Y985To99
import Suite.FranklV22YZLateAllowance136Middle135To15BUpper999Y99To995
import Suite.FranklV22YZLateAllowance136Middle135To15BUpper999Y995To999
import Suite.FranklV22YZLateAllowance136Middle18To20TopClosed

namespace FranklV22YZLateAllowance136Middle135To15BFullUpper
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore highEdge)
open FranklV22YZLateAllowance136Middle18To20TopClosed (original_136_middle_small_full_top_B)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_high_135_to15 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.135:ℝ) 0.15) (Y : y∈Icc (0.94:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases H0 : y≤(0.96:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15BUpper999Y94To96.original_136_B_middle135to15_upper999_y94to96 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y94To96.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y94To96.upperY,Rat.cast_ofScientific] using And.intro Y.1 H0) W F
  by_cases H1 : y≤(0.97:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15BUpper999Y96To97.original_136_B_middle135to15_upper999_y96to97 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y96To97.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y96To97.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H0).le H1) W F
  by_cases H2 : y≤(0.985:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15BUpper999Y97To985.original_136_B_middle135to15_upper999_y97to985 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y97To985.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y97To985.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H1).le H2) W F
  by_cases H3 : y≤(0.99:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15BUpper999Y985To99.original_136_B_middle135to15_upper999_y985to99 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y985To99.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y985To99.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H2).le H3) W F
  by_cases H4 : y≤(0.995:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15BUpper999Y99To995.original_136_B_middle135to15_upper999_y99to995 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y99To995.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y99To995.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H3).le H4) W F
  by_cases H5 : y≤(0.999:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15BUpper999Y995To999.original_136_B_middle135to15_upper999_y995to999 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y995To999.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15BUpper999Y995To999.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H4).le H5) W F

  have X' : Holds smallRateCore x := by
    norm_num [Holds,smallRateCore,Rat.cast_ofScientific]
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have Y' : Holds highEdge y := by
    simpa only [Holds,highEdge,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge H5).le Y.2
  exact (by norm_num : (0:ℝ)<0.0001).trans (original_136_middle_small_full_top_B Q X' Y' F)
end FranklV22YZLateAllowance136Middle135To15BFullUpper
#print axioms FranklV22YZLateAllowance136Middle135To15BFullUpper.actual_136_B_high_135_to15
