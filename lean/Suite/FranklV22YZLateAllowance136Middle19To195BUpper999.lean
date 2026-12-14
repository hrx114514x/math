import Suite.FranklV22YZLateAllowance136Middle19To195BUpper999Y94To97
import Suite.FranklV22YZLateAllowance136Middle19To195BUpper999Y97To99
import Suite.FranklV22YZLateAllowance136Middle19To195BUpper999Y99To995
import Suite.FranklV22YZLateAllowance136Middle19To195BUpper999Y995To999
namespace FranklV22YZLateAllowance136Middle19To195BUpper999
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
def slabX : QInterval := ⟨0.19,0.195⟩
def slabY : QInterval := ⟨0.94,0.999⟩
theorem original_136_B_middle19to195_upper999 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds slabX x) (Y : Holds slabY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have T := Y
  norm_num [slabY,Holds,Rat.cast_ofScientific] at T
  by_cases h0 : y≤(97/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle19To195BUpper999Y94To97.original_136_B_middle19to195_upper999_y94to97 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle19To195BUpper999Y94To97.upperY,Holds,Rat.cast_ofScientific]; exact And.intro T.1 h0) W Fit
  by_cases h1 : y≤(99/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle19To195BUpper999Y97To99.original_136_B_middle19to195_upper999_y97to99 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle19To195BUpper999Y97To99.upperY,Holds,Rat.cast_ofScientific]; exact And.intro (le_of_lt (lt_of_not_ge h0)) h1) W Fit
  by_cases h2 : y≤(199/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle19To195BUpper999Y99To995.original_136_B_middle19to195_upper999_y99to995 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle19To195BUpper999Y99To995.upperY,Holds,Rat.cast_ofScientific]; exact And.intro (le_of_lt (lt_of_not_ge h1)) h2) W Fit
  · exact FranklV22YZLateAllowance136Middle19To195BUpper999Y995To999.original_136_B_middle19to195_upper999_y995to999 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle19To195BUpper999Y995To999.upperY,Holds,Rat.cast_ofScientific]; exact And.intro (le_of_lt (lt_of_not_ge h2)) T.2) W Fit
end FranklV22YZLateAllowance136Middle19To195BUpper999
#print axioms FranklV22YZLateAllowance136Middle19To195BUpper999.original_136_B_middle19to195_upper999

