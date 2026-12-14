import Suite.FranklV22YZLateAllowance136NearDiagonalBWhole999
import Suite.FranklV22YZLateAllowance136NearDiagonalBTopClosed
namespace FranklV22YZLateAllowance136NearDiagonalBClosedFull
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136NearDiagonal (nearX)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeY : QInterval := ⟨0.856,1⟩

theorem original_136_B_near_diagonal_closed_full {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds nearX x) (Y : Holds wholeY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have hy := Y
  norm_num [Holds,wholeY,Rat.cast_ofScientific] at hy
  rcases le_total y (0.999:ℝ) with h|h
  · apply FranklV22YZLateAllowance136NearDiagonalBWhole999.original_136_B_near_diagonal_whole999 Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalBWhole999.wholeY,Rat.cast_ofScientific]
    exact ⟨by linarith [hy.1],by linarith⟩
  · apply FranklV22YZLateAllowance136NearDiagonalBTopClosed.original_136_near_diagonal_closed_top_B Q X _ Fit
    norm_num [Holds,FranklV22YZLateAllowance136UpperIncreasingNumerics.topY,Rat.cast_ofScientific]
    exact ⟨by linarith,by linarith [hy.2]⟩

#print axioms original_136_B_near_diagonal_closed_full
end FranklV22YZLateAllowance136NearDiagonalBClosedFull
