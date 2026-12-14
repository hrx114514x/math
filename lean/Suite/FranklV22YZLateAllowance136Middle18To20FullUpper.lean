import Suite.FranklV22YZLateAllowance136Middle18To20TopClosed
import Suite.FranklV22YZLateAllowance136Middle18To1875AUpper999
import Suite.FranklV22YZLateAllowance136Middle1875To19AUpper999
import Suite.FranklV22YZLateAllowance136Middle19To195AUpper999
import Suite.FranklV22YZLateAllowance136Middle195To20AUpper999
import Suite.FranklV22YZLateAllowance136Middle18To1875BUpper999
import Suite.FranklV22YZLateAllowance136Middle1875To19BUpper999
import Suite.FranklV22YZLateAllowance136Middle19To195BUpper999
import Suite.FranklV22YZLateAllowance136Middle195To20BUpper999
namespace FranklV22YZLateAllowance136Middle18To20FullUpper
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136HighEdgeNumerics (highEdge)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAllowance136Middle18To20TopClosed (topX)
def upperY : QInterval := ⟨0.94,1⟩

theorem original_136_middle18to20_full_upper_A {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds topX x) (Y : Holds upperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have J := Y
  have T := X
  norm_num [upperY,topX,Holds,Rat.cast_ofScientific] at J T
  by_cases hy : y≤(999/1000:ℝ)
  · by_cases h0 : x≤(3/16:ℝ)
    · exact FranklV22YZLateAllowance136Middle18To1875AUpper999.original_136_A_middle18to1875_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle18To1875AUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨T.1,h0⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle18To1875AUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
    by_cases h1 : x≤(19/100:ℝ)
    · exact FranklV22YZLateAllowance136Middle1875To19AUpper999.original_136_A_middle1875to19_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h0),h1⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle1875To19AUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
    by_cases h2 : x≤(39/200:ℝ)
    · exact FranklV22YZLateAllowance136Middle19To195AUpper999.original_136_A_middle19to195_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle19To195AUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h1),h2⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle19To195AUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
    · exact FranklV22YZLateAllowance136Middle195To20AUpper999.original_136_A_middle195to20_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle195To20AUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h2),T.2⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle195To20AUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
  · exact FranklV22YZLateAllowance136Middle18To20TopClosed.original_136_middle18to20_top_closed_A Q X
       (by norm_num [Holds,highEdge,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge hy),J.2⟩) Fit

theorem original_136_middle18to20_full_upper_B {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds topX x) (Y : Holds upperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have J := Y
  have T := X
  norm_num [upperY,topX,Holds,Rat.cast_ofScientific] at J T
  by_cases hy : y≤(999/1000:ℝ)
  · by_cases h0 : x≤(3/16:ℝ)
    · exact FranklV22YZLateAllowance136Middle18To1875BUpper999.original_136_B_middle18to1875_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle18To1875BUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨T.1,h0⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle18To1875BUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
    by_cases h1 : x≤(19/100:ℝ)
    · exact FranklV22YZLateAllowance136Middle1875To19BUpper999.original_136_B_middle1875to19_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h0),h1⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle1875To19BUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
    by_cases h2 : x≤(39/200:ℝ)
    · exact FranklV22YZLateAllowance136Middle19To195BUpper999.original_136_B_middle19to195_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle19To195BUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h1),h2⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle19To195BUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
    · exact FranklV22YZLateAllowance136Middle195To20BUpper999.original_136_B_middle195to20_upper999 Q
        (by norm_num [FranklV22YZLateAllowance136Middle195To20BUpper999.slabX,Holds,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge h2),T.2⟩)
        (by norm_num [FranklV22YZLateAllowance136Middle195To20BUpper999.slabY,Holds,Rat.cast_ofScientific]; exact ⟨J.1,hy⟩) W Fit
  · exact FranklV22YZLateAllowance136Middle18To20TopClosed.original_136_middle18to20_top_closed_B Q X
       (by norm_num [Holds,highEdge,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge hy),J.2⟩) Fit
#print axioms original_136_middle18to20_full_upper_A
#print axioms original_136_middle18to20_full_upper_B
end FranklV22YZLateAllowance136Middle18To20FullUpper

