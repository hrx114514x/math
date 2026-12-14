import Suite.FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To999
import Suite.FranklV22YZLateAllowance136Middle1775To18AUpper999Y995To999
namespace FranklV22YZLateAllowance136Middle175To18AUpper999Y995To999
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
def upperX : QInterval := ⟨0.175,0.18⟩
def upperY : QInterval := ⟨0.995,0.999⟩
theorem original_136_A_middle175to18_upper999_y995to999 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds upperX x) (Y : Holds upperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have T := X
  norm_num [Holds,upperX,Rat.cast_ofScientific] at T
  by_cases E : x≤(71/400:ℝ)
  · exact FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To999.original_136_A_middle175to1775_upper999_y995to999 Q
      (by norm_num [Holds,FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To999.upperX,Rat.cast_ofScientific]; exact ⟨T.1,E⟩) Y W Fit
  · exact FranklV22YZLateAllowance136Middle1775To18AUpper999Y995To999.original_136_A_middle1775to18_upper999_y995to999 Q
      (by norm_num [Holds,FranklV22YZLateAllowance136Middle1775To18AUpper999Y995To999.upperX,Rat.cast_ofScientific]; exact ⟨le_of_lt (lt_of_not_ge E),T.2⟩) Y W Fit
#print axioms original_136_A_middle175to18_upper999_y995to999
end FranklV22YZLateAllowance136Middle175To18AUpper999Y995To999

