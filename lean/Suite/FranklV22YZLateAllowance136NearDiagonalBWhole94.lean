import Suite.FranklV22YZLateAllowance136NearDiagonalBFull
import Suite.FranklV22YZLateAllowance136NearDiagonalBUpper94
namespace FranklV22YZLateAllowance136NearDiagonalBWhole94
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136NearDiagonal (nearX)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeY : QInterval := ⟨0.856,0.94⟩

theorem original_136_B_near_diagonal_whole94 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds nearX x) (Y : Holds wholeY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have hy := Y
  norm_num [Holds,wholeY,Rat.cast_ofScientific] at hy
  rcases le_total y (0.90:ℝ) with h|h
  · apply FranklV22YZLateAllowance136NearDiagonalBFull.original_136_B_near_diagonal_full Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalBFull.fullY,Rat.cast_ofScientific]
    exact ⟨by linarith [hy.1],by linarith⟩
  · apply FranklV22YZLateAllowance136NearDiagonalBUpper94.original_136_B_near_diagonal_upper94 Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalBUpper94.upperY,Rat.cast_ofScientific]
    exact ⟨by linarith,by linarith [hy.2]⟩

#print axioms original_136_B_near_diagonal_whole94
end FranklV22YZLateAllowance136NearDiagonalBWhole94
