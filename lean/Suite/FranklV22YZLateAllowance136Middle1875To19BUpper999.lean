import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999Y94To97
import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999Y97To9775
import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999Y9775To985
import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999Y985To99
import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999Y99To995
import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999Y995To999
namespace FranklV22YZLateAllowance136Middle1875To19BUpper999
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
def slabX : QInterval := ⟨0.1875,0.19⟩
def slabY : QInterval := ⟨0.94,0.999⟩
theorem original_136_B_middle1875to19_upper999 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds slabX x) (Y : Holds slabY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have T := Y
  norm_num [slabY,Holds,Rat.cast_ofScientific] at T
  by_cases h0 : y≤(97/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19BUpper999Y94To97.original_136_B_middle1875to19_upper999_y94to97 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999Y94To97.slabY,Holds,Rat.cast_ofScientific]; exact ⟨T.1,h0⟩) W Fit
  by_cases h1 : y≤(391/400:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19BUpper999Y97To9775.original_136_B_middle1875to19_upper999_y97to9775 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999Y97To9775.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h0),h1⟩) W Fit
  by_cases h2 : y≤(197/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19BUpper999Y9775To985.original_136_B_middle1875to19_upper999_y9775to985 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999Y9775To985.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h1),h2⟩) W Fit
  by_cases h3 : y≤(99/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19BUpper999Y985To99.original_136_B_middle1875to19_upper999_y985to99 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999Y985To99.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h2),h3⟩) W Fit
  by_cases h4 : y≤(199/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19BUpper999Y99To995.original_136_B_middle1875to19_upper999_y99to995 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999Y99To995.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h3),h4⟩) W Fit
  · exact FranklV22YZLateAllowance136Middle1875To19BUpper999Y995To999.original_136_B_middle1875to19_upper999_y995to999 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999Y995To999.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h4),T.2⟩) W Fit
end FranklV22YZLateAllowance136Middle1875To19BUpper999
#print axioms FranklV22YZLateAllowance136Middle1875To19BUpper999.original_136_B_middle1875to19_upper999

