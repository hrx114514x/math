import Suite.FranklV22YZLateAllowance136Middle135To15AUpper999Y94To955
import Suite.FranklV22YZLateAllowance136Middle135To15AUpper999Y955To97
import Suite.FranklV22YZLateAllowance136Middle135To15AUpper999Y97To985
import Suite.FranklV22YZLateAllowance136Middle135To15AUpper999Y985To995
import Suite.FranklV22YZLateAllowance136Middle135To15AUpper999Y995To999
import Suite.FranklV22YZLateAllowance136Middle18To20TopClosed

namespace FranklV22YZLateAllowance136Middle135To15AFullUpper
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore highEdge)
open FranklV22YZLateAllowance136Middle18To20TopClosed (original_136_middle_small_full_top_A)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_high_135_to15 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.135:ℝ) 0.15) (Y : y∈Icc (0.94:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases H0 : y≤(0.955:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15AUpper999Y94To955.original_136_A_middle135to15_upper999_y94to955 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y94To955.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y94To955.upperY,Rat.cast_ofScientific] using And.intro Y.1 H0) W F
  by_cases H1 : y≤(0.97:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15AUpper999Y955To97.original_136_A_middle135to15_upper999_y955to97 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y955To97.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y955To97.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H0).le H1) W F
  by_cases H2 : y≤(0.985:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15AUpper999Y97To985.original_136_A_middle135to15_upper999_y97to985 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y97To985.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y97To985.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H1).le H2) W F
  by_cases H3 : y≤(0.995:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15AUpper999Y985To995.original_136_A_middle135to15_upper999_y985to995 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y985To995.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y985To995.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H2).le H3) W F
  by_cases H4 : y≤(0.999:ℝ)
  · exact FranklV22YZLateAllowance136Middle135To15AUpper999Y995To999.original_136_A_middle135to15_upper999_y995to999 Q
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y995To999.upperX,Rat.cast_ofScientific] using X)
      (by simpa only [Holds,FranklV22YZLateAllowance136Middle135To15AUpper999Y995To999.upperY,Rat.cast_ofScientific] using And.intro (lt_of_not_ge H3).le H4) W F

  have X' : Holds smallRateCore x := by
    norm_num [Holds,smallRateCore,Rat.cast_ofScientific]
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have Y' : Holds highEdge y := by
    simpa only [Holds,highEdge,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge H4).le Y.2
  exact (by norm_num : (0:ℝ)<0.00005).trans (original_136_middle_small_full_top_A Q X' Y' F)
end FranklV22YZLateAllowance136Middle135To15AFullUpper
#print axioms FranklV22YZLateAllowance136Middle135To15AFullUpper.actual_136_A_high_135_to15
