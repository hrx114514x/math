import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y94To955
import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y955To96
import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y96To97
import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y97To9775
import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y9775To985
import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y985To99
import Suite.FranklV22YZLateAllowance136Middle17To175AUpper999Y99To995
import Suite.FranklV22YZLateAllowance136Middle17To175AClosedFrom995
namespace FranklV22YZLateAllowance136Middle17To175AFullUpper
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
def slabX : QInterval := ⟨0.17,0.175⟩
def slabY : QInterval := ⟨0.94,1⟩

theorem original_136_middle17to175_full_upper_A {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds slabX x) (Y : Holds slabY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have T := Y
  norm_num [slabY,Holds,Rat.cast_ofScientific] at T
  by_cases h0 : y≤(191/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y94To955.original_136_A_middle17to175_upper999_y94to955 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y94To955.upperY,Holds,Rat.cast_ofScientific]; exact ⟨T.1,h0⟩) W Fit
  by_cases h1 : y≤(24/25:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y955To96.original_136_A_middle17to175_upper999_y955to96 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y955To96.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h0),h1⟩) W Fit
  by_cases h2 : y≤(97/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y96To97.original_136_A_middle17to175_upper999_y96to97 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y96To97.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h1),h2⟩) W Fit
  by_cases h3 : y≤(391/400:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y97To9775.original_136_A_middle17to175_upper999_y97to9775 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y97To9775.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h2),h3⟩) W Fit
  by_cases h4 : y≤(197/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y9775To985.original_136_A_middle17to175_upper999_y9775to985 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y9775To985.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h3),h4⟩) W Fit
  by_cases h5 : y≤(99/100:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y985To99.original_136_A_middle17to175_upper999_y985to99 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y985To99.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h4),h5⟩) W Fit
  by_cases h6 : y≤(199/200:ℝ)
  · exact FranklV22YZLateAllowance136Middle17To175AUpper999Y99To995.original_136_A_middle17to175_upper999_y99to995 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle17To175AUpper999Y99To995.upperY,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h5),h6⟩) W Fit
  · exact (by norm_num : (0:ℝ)<0.00005).trans
      (FranklV22YZLateAllowance136Middle17To175AClosedFrom995.actual_profileA_closed_from995 Q X
        (by norm_num [FranklV22YZLateAllowance136EarlyHighLocal995.collar,Holds,Rat.cast_ofScientific]
            exact ⟨le_of_lt (lt_of_not_ge h6),T.2⟩) Fit)
#print axioms original_136_middle17to175_full_upper_A
end FranklV22YZLateAllowance136Middle17To175AFullUpper

