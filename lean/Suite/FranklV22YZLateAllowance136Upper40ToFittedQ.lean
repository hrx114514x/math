import Suite.FranklV22YZLateAllowance136Upper40ToFittedQA
import Suite.FranklV22YZLateAllowance136Upper40ToFittedQB

namespace FranklV22YZLateAllowance136Upper40ToFittedQ
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_upper_40_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandA q) (L : (0.40:ℝ)≤x) (XY : x≤y)
    (Y : Holds wholeUpperY y) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w :=
  FranklV22YZLateAllowance136Upper40ToFittedQA.actual_136_A_upper_40_to_fitted_q Q L XY Y W F
#print axioms actual_136_A_upper_40_to_fitted_q

theorem actual_136_B_upper_40_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandB q) (L : (0.40:ℝ)≤x) (XY : x≤y)
    (Y : Holds wholeUpperY y) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w :=
  FranklV22YZLateAllowance136Upper40ToFittedQB.actual_136_B_upper_40_to_fitted_q Q L XY Y W F
#print axioms actual_136_B_upper_40_to_fitted_q
end FranklV22YZLateAllowance136Upper40ToFittedQ
