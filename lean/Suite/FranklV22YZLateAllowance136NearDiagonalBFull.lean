import Suite.FranklV22YZLateAllowance136NearDiagonal
import Suite.FranklV22YZLateAllowance136NearDiagonalBGapHigh

namespace FranklV22YZLateAllowance136NearDiagonalBFull
open Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136NearDiagonal (nearX nearYB original_136_B_near_diagonal_any_weight)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def fullY : QInterval := ⟨0.856,0.90⟩

theorem original_136_B_near_diagonal_full {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds nearX x) (Y : Holds fullY y) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have hy := Y
  norm_num [Holds,fullY,Rat.cast_ofScientific] at hy
  rcases le_total y (0.885:ℝ) with h|h
  · apply original_136_B_near_diagonal_any_weight X _ W
    norm_num [Holds,nearYB,Rat.cast_ofScientific]
    exact ⟨by linarith [hy.1],by linarith⟩
  · apply FranklV22YZLateAllowance136NearDiagonalBGapHigh.original_136_B_near_diagonal_gap_high Q X _ W Fit
    norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalBGapHigh.gapY,Rat.cast_ofScientific]
    exact ⟨by linarith,by linarith [hy.2]⟩

#print axioms original_136_B_near_diagonal_full
end FranklV22YZLateAllowance136NearDiagonalBFull
