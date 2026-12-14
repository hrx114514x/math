import Suite.FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds
import Suite.FranklV22YZLateAllowance136LowX0125To025LowerSeam

namespace FranklV22YZLateAllowance136LowX0125To025LowerTo90
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds
  (lowerX lowerY actual_profileA_lower_paired_fast actual_profileB_lower_paired_fast)
open FranklV22YZLateAllowance136LowX0125To025LowerSeam
  (yBand actual_136_A_low0125to025_remaining_lower actual_136_B_low0125to025_remaining_lower)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def throughY (q : ℚ) : QInterval := ⟨q,0.90⟩

private theorem split_y {ql : ℚ} {y : ℝ} (Y : Holds (throughY ql) y) :
    Holds (lowerY ql) y ∨ Holds yBand y := by
  have H : (ql:ℝ)≤y ∧ y≤(0.90:ℝ) := by
    simpa only [Holds,throughY,Rat.cast_ofScientific] using Y
  by_cases h : y≤(0.88:ℝ)
  · left
    simpa only [Holds,lowerY,Rat.cast_ofScientific] using And.intro H.1 h
  · right
    simpa only [Holds,yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge h).le H.2

theorem actual_136_A_low0125to025_lower_through90 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds lowerX x) (Y : Holds (throughY 0.85) y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  rcases split_y Y with L|H
  · exact actual_profileA_lower_paired_fast Q X L W Fit
  · exact actual_136_A_low0125to025_remaining_lower Q X H W Fit

theorem actual_136_B_low0125to025_lower_through90 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds lowerX x) (Y : Holds (throughY 0.856) y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  rcases split_y Y with L|H
  · exact actual_profileB_lower_paired_fast Q X L W Fit
  · exact actual_136_B_low0125to025_remaining_lower Q X H W Fit

end FranklV22YZLateAllowance136LowX0125To025LowerTo90
#print axioms FranklV22YZLateAllowance136LowX0125To025LowerTo90.actual_136_A_low0125to025_lower_through90
#print axioms FranklV22YZLateAllowance136LowX0125To025LowerTo90.actual_136_B_low0125to025_lower_through90

