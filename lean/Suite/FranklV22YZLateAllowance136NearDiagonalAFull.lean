import Suite.FranklV22YZLateAllowance136NearDiagonal
import Suite.FranklV22YZLateAllowance136NearDiagonalAGapLow
import Suite.FranklV22YZLateAllowance136NearDiagonalAGapHigh
import Suite.FranklV22YZLateAllowance136NearDiagonalATop

namespace FranklV22YZLateAllowance136NearDiagonalAFull
open Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateAllowance136NearDiagonal (nearX nearYA original_136_A_near_diagonal_any_weight)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def fullY : QInterval := ⟨0.85,0.90⟩

theorem original_136_A_near_diagonal_full {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds nearX x) (Y : Holds fullY y) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have hy := Y
  norm_num [Holds,fullY,Rat.cast_ofScientific] at hy
  by_cases h₁ : y≤(0.875:ℝ)
  · apply original_136_A_near_diagonal_any_weight X _ W
    norm_num [Holds,nearYA,Rat.cast_ofScientific]
    exact ⟨by linarith [hy.1],by linarith⟩
  · by_cases h₂ : y≤(0.884:ℝ)
    · apply FranklV22YZLateAllowance136NearDiagonalAGapLow.original_136_A_near_diagonal_gap_low Q X _ W Fit
      norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAGapLow.gapY,Rat.cast_ofScientific]
      exact ⟨by linarith only [le_of_not_ge h₁],by linarith⟩
    · by_cases h₃ : y≤(0.8925:ℝ)
      · apply FranklV22YZLateAllowance136NearDiagonalAGapHigh.original_136_A_near_diagonal_gap_high Q X _ W Fit
        norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalAGapHigh.gapY,Rat.cast_ofScientific]
        exact ⟨by linarith only [le_of_not_ge h₂],by linarith⟩
      · apply FranklV22YZLateAllowance136NearDiagonalATop.original_136_A_near_diagonal_top Q X _ W Fit
        norm_num [Holds,FranklV22YZLateAllowance136NearDiagonalATop.topY,Rat.cast_ofScientific]
        exact ⟨by linarith only [le_of_not_ge h₃],by linarith [hy.2]⟩

#print axioms original_136_A_near_diagonal_full
end FranklV22YZLateAllowance136NearDiagonalAFull
