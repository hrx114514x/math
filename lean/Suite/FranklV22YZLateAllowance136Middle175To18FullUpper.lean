import Suite.FranklV22YZLateAllowance136Middle175To18AUpper999
import Suite.FranklV22YZLateAllowance136Middle175To18BUpper999
import Suite.FranklV22YZLateAllowance136Middle18To20TopClosed

namespace FranklV22YZLateAllowance136Middle175To18FullUpper
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore highEdge)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAllowance136Middle18To20TopClosed
def slabX : QInterval := ⟨0.175,0.18⟩
def slabY : QInterval := ⟨0.94,1⟩
theorem original_136_middle175to18_full_upper_A {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds slabX x) (Y : Holds slabY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have U := Y
  norm_num [Holds,slabY,Rat.cast_ofScientific] at U
  by_cases E : y≤(999/1000:ℝ)
  · exact FranklV22YZLateAllowance136Middle175To18AUpper999.original_136_A_middle175to18_upper999 Q X
      (by norm_num [Holds,FranklV22YZLateAllowance136Middle175To18AUpper999.slabY,Rat.cast_ofScientific]; exact ⟨U.1,E⟩) W Fit
  · have C : Holds smallRateCore x := by
      norm_num [Holds,smallRateCore,slabX,Rat.cast_ofScientific] at X ⊢
      exact ⟨by linarith [X.1], by linarith [X.2]⟩
    have D : Holds highEdge y := by
      norm_num [Holds,highEdge,Rat.cast_ofScientific]
      exact ⟨le_of_lt (lt_of_not_ge E), U.2⟩
    exact (by norm_num : (0:ℝ)<0.00005).trans
      (original_136_middle_small_full_top_A Q C D Fit)

theorem original_136_middle175to18_full_upper_B {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds slabX x) (Y : Holds slabY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have U := Y
  norm_num [Holds,slabY,Rat.cast_ofScientific] at U
  by_cases E : y≤(999/1000:ℝ)
  · exact FranklV22YZLateAllowance136Middle175To18BUpper999.original_136_B_middle175to18_upper999 Q X
      (by norm_num [Holds,FranklV22YZLateAllowance136Middle175To18BUpper999.slabY,Rat.cast_ofScientific]; exact ⟨U.1,E⟩) W Fit
  · have C : Holds smallRateCore x := by
      norm_num [Holds,smallRateCore,slabX,Rat.cast_ofScientific] at X ⊢
      exact ⟨by linarith [X.1], by linarith [X.2]⟩
    have D : Holds highEdge y := by
      norm_num [Holds,highEdge,Rat.cast_ofScientific]
      exact ⟨le_of_lt (lt_of_not_ge E), U.2⟩
    exact (by norm_num : (0:ℝ)<0.0001).trans
      (original_136_middle_small_full_top_B Q C D Fit)
#print axioms original_136_middle175to18_full_upper_A
#print axioms original_136_middle175to18_full_upper_B
end FranklV22YZLateAllowance136Middle175To18FullUpper

