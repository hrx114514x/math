import Suite.FranklV22YZLateAllowance136Inner3240
import Suite.FranklV22YZLateAllowance136Central4082

namespace FranklV22YZLateAllowance136Central3282
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Yband)
open FranklV22YZLateAllowance136Central4082 (wholeX actual_136_A_central_40_82 actual_136_B_central_40_82)
open FranklV22YZLateAllowance136Inner3240 (lowerX actual_profileA_inner3240_paired_fast actual_profileB_inner3240_paired_fast)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

def largerX : QInterval := ⟨0.32,0.82⟩

private theorem split_x {x : ℝ} (X : Holds largerX x) : Holds lowerX x ∨ Holds wholeX x := by
  have H : (0.32:ℝ)≤x ∧ x≤(0.82:ℝ) := by
    simpa only [Holds,largerX,Rat.cast_ofScientific] using X
  by_cases L : x≤(0.40:ℝ)
  · left
    simpa only [Holds,lowerX,Rat.cast_ofScientific] using And.intro H.1 L
  · right
    simpa only [Holds,wholeX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le H.2

theorem actual_136_A_central_32_82 {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds largerX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  rcases split_x X with L|R
  · exact actual_profileA_inner3240_paired_fast Q L Y W Fit
  · exact actual_136_A_central_40_82 Q R Y W Fit

theorem actual_136_B_central_32_82 {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds largerX x) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  rcases split_x X with L|R
  · exact actual_profileB_inner3240_paired_fast Q L Y W Fit
  · exact actual_136_B_central_40_82 Q R Y W Fit

#print axioms actual_136_A_central_32_82
#print axioms actual_136_B_central_32_82
end FranklV22YZLateAllowance136Central3282
