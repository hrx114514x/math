import Suite.FranklV22YZLateAllowance136NearDiagonalAWhole999
import Suite.FranklV22YZLateAllowance136NearDiagonalATopClosed
namespace FranklV22YZLateAllowance136NearDiagonalAClosedFull
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateAllowance136NearDiagonal (nearX)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeY : QInterval := ⟨0.85,1⟩

theorem original_136_A_near_diagonal_closed_full {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds nearX x) (Y : Holds wholeY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have hy := Y
  norm_num [Holds,wholeY,Rat.cast_ofScientific] at hy
  rcases le_total y (0.999:ℝ) with h|h
  · apply FranklV22YZLateAllowance136NearDiagonalAWhole999.original_136_A_near_diagonal_whole999 Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAWhole999.wholeY,Rat.cast_ofScientific]
    exact ⟨by linarith [hy.1],by linarith⟩
  · apply FranklV22YZLateAllowance136NearDiagonalATopClosed.original_136_near_diagonal_closed_top_A Q X _ Fit
    norm_num [Holds,FranklV22YZLateAllowance136UpperIncreasingNumerics.topY,Rat.cast_ofScientific]
    exact ⟨by linarith,by linarith [hy.2]⟩

#print axioms original_136_A_near_diagonal_closed_full
end FranklV22YZLateAllowance136NearDiagonalAClosedFull
