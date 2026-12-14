import Suite.FranklV22YZLateAllowance136LowerB76To82GapHighLeft
import Suite.FranklV22YZLateAllowance136LowerB76To82GapHighRight

namespace FranklV22YZLateAllowance136LowerB76To82GapHigh
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def xBand : QInterval := ⟨0.76,0.82⟩
def yBand : QInterval := ⟨0.885,0.90⟩

theorem actual_136_B_lower_76_to_82_gap_high {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : Holds yBand y)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  have HX := X
  norm_num [Holds,xBand,Rat.cast_ofScientific] at HX
  by_cases H : x≤(0.79:ℝ)
  · apply FranklV22YZLateAllowance136LowerB76To82GapHighLeft.actual_136_B_lower_76_to_82_gap_high Q _ Y W F
    norm_num [Holds,FranklV22YZLateAllowance136LowerB76To82GapHighLeft.xBand,Rat.cast_ofScientific]
    constructor <;> linarith
  · apply FranklV22YZLateAllowance136LowerB76To82GapHighRight.actual_136_B_lower_76_to_82_gap_high Q _ Y W F
    norm_num [Holds,FranklV22YZLateAllowance136LowerB76To82GapHighRight.xBand,Rat.cast_ofScientific]
    constructor <;> linarith

#print axioms actual_136_B_lower_76_to_82_gap_high
end FranklV22YZLateAllowance136LowerB76To82GapHigh
