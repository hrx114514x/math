import Suite.FranklV22YZLateAllowance136NearDiagonalAWhole94
import Suite.FranklV22YZLateAllowance136NearDiagonalAUpper999
namespace FranklV22YZLateAllowance136NearDiagonalAWhole999
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateAllowance136NearDiagonal (nearX)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeY : QInterval := ⟨0.85,0.999⟩

theorem original_136_A_near_diagonal_whole999 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds nearX x) (Y : Holds wholeY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have hy := Y
  norm_num [Holds,wholeY,Rat.cast_ofScientific] at hy
  rcases le_total y (0.94:ℝ) with h|h
  · apply FranklV22YZLateAllowance136NearDiagonalAWhole94.original_136_A_near_diagonal_whole94 Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAWhole94.wholeY,Rat.cast_ofScientific]
    exact ⟨by linarith [hy.1],by linarith⟩
  · apply FranklV22YZLateAllowance136NearDiagonalAUpper999.original_136_A_near_diagonal_upper999 Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAUpper999.upperY,Rat.cast_ofScientific]
    exact ⟨by linarith,by linarith [hy.2]⟩

#print axioms original_136_A_near_diagonal_whole999
end FranklV22YZLateAllowance136NearDiagonalAWhole999
