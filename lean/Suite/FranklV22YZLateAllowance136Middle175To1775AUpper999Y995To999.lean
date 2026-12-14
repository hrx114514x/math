import Suite.FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To997
import Suite.FranklV22YZLateAllowance136Middle175To1775AClosedFrom997
import Suite.FranklV22YZLateAllowance136EarlyHighSplit997
namespace FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To999
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
def upperX : QInterval := ⟨0.175,0.1775⟩
def upperY : QInterval := ⟨0.995,0.999⟩
theorem original_136_A_middle175to1775_upper999_y995to999 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds upperX x) (Y : Holds upperY y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have T := Y
  norm_num [upperY,Holds,Rat.cast_ofScientific] at T
  by_cases h0 : y≤(997/1000:ℝ)
  · exact FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To997.original_136_A_middle175to1775_upper999_y995to997 Q X
      (by norm_num [FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To997.upperY,Holds,Rat.cast_ofScientific]; exact ⟨T.1,h0⟩) W Fit
  · have V : Holds FranklV22YZLateAllowance136EarlyHighSplit997.collar y := by
      norm_num [Holds,FranklV22YZLateAllowance136EarlyHighSplit997.collar,Rat.cast_ofScientific]
      exact ⟨le_of_lt (lt_of_not_ge h0), by linarith [T.2]⟩
    exact (by norm_num : (0:ℝ)<0.00005).trans
      (FranklV22YZLateAllowance136Middle175To1775AClosedFrom997.actual_profileA_closed_from997 Q X V Fit)
end FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To999
#print axioms FranklV22YZLateAllowance136Middle175To1775AUpper999Y995To999.original_136_A_middle175to1775_upper999_y995to999

