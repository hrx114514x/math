import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y94To97
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y97To9775
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y9775To985
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y985To9875
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y9875To99
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y99To9925
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y9925To995
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y995To997
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y997To998
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999Y998To999
namespace FranklV22YZLateAllowance136Middle1875To19AUpper999
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
def slabX : QInterval := ⟨0.1875,0.19⟩
def slabY : QInterval := ⟨0.94,0.999⟩
theorem original_136_A_middle1875to19_upper999 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds slabX x) (Y : Holds slabY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have T := Y
  norm_num [slabY,Holds,Rat.cast_ofScientific] at T
  by_cases h0 : y≤(97/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y94To97.original_136_A_middle1875to19_upper999_y94to97 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y94To97.slabY,Holds,Rat.cast_ofScientific]; exact ⟨T.1,h0⟩) W Fit
  by_cases h1 : y≤(391/400:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y97To9775.original_136_A_middle1875to19_upper999_y97to9775 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y97To9775.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h0),h1⟩) W Fit
  by_cases h2 : y≤(197/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y9775To985.original_136_A_middle1875to19_upper999_y9775to985 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y9775To985.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h1),h2⟩) W Fit
  by_cases h3 : y≤(79/80:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y985To9875.original_136_A_middle1875to19_upper999_y985to9875 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y985To9875.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h2),h3⟩) W Fit
  by_cases h4 : y≤(99/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y9875To99.original_136_A_middle1875to19_upper999_y9875to99 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y9875To99.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h3),h4⟩) W Fit
  by_cases h5 : y≤(397/400:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y99To9925.original_136_A_middle1875to19_upper999_y99to9925 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y99To9925.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h4),h5⟩) W Fit
  by_cases h6 : y≤(199/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y9925To995.original_136_A_middle1875to19_upper999_y9925to995 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y9925To995.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h5),h6⟩) W Fit
  by_cases h7 : y≤(997/1000:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y995To997.original_136_A_middle1875to19_upper999_y995to997 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y995To997.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h6),h7⟩) W Fit
  by_cases h8 : y≤(499/500:ℝ)
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y997To998.original_136_A_middle1875to19_upper999_y997to998 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y997To998.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h7),h8⟩) W Fit
  · exact FranklV22YZLateAllowance136Middle1875To19AUpper999Y998To999.original_136_A_middle1875to19_upper999_y998to999 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999Y998To999.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h8),T.2⟩) W Fit
end FranklV22YZLateAllowance136Middle1875To19AUpper999
#print axioms FranklV22YZLateAllowance136Middle1875To19AUpper999.original_136_A_middle1875to19_upper999

