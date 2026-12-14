import Suite.FranklV22YZLateAllowance136Central2082
import Suite.FranklV22YZLateAllowance136NearDiagonalAUpper94
import Suite.FranklV22YZLateAllowance136NearDiagonalBUpper94

namespace FranklV22YZLateAllowance136Central2085
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Yband)
open FranklV22YZLateAllowance136Central2082
  (fullCentralX actual_136_A_central_20_82 actual_136_B_central_20_82)
open FranklV22YZLateAllowance136NearDiagonalAUpper94 (upperX original_136_A_near_diagonal_upper94)
open FranklV22YZLateAllowance136NearDiagonalBUpper94 (original_136_B_near_diagonal_upper94)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def wholeCentralX : QInterval := ⟨0.20,0.85⟩

private theorem split_x {x : ℝ} (X : Holds wholeCentralX x) : Holds fullCentralX x ∨ Holds upperX x := by
  have H : (0.20:ℝ)≤x ∧ x≤(0.85:ℝ) := by
    simpa only [Holds,wholeCentralX,Rat.cast_ofScientific] using X
  by_cases L : x≤(0.82:ℝ)
  · left
    simpa only [Holds,fullCentralX,Rat.cast_ofScientific] using And.intro H.1 L
  · right
    simpa only [Holds,upperX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le H.2

theorem actual_136_A_central_20_85 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds wholeCentralX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileA x y w := by
  rcases split_x X with L|R
  · exact (by norm_num : (0:ℝ)<0.0001).trans (actual_136_A_central_20_82 Q L Y W Fit)
  · exact original_136_A_near_diagonal_upper94 Q R Y W Fit

theorem actual_136_B_central_20_85 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds wholeCentralX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileB x y w := by
  rcases split_x X with L|R
  · exact (by norm_num : (0:ℝ)<0.0001).trans (actual_136_B_central_20_82 Q L Y W Fit)
  · exact original_136_B_near_diagonal_upper94 Q R Y W Fit

#print axioms actual_136_A_central_20_85
#print axioms actual_136_B_central_20_85
end FranklV22YZLateAllowance136Central2085
