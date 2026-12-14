import Suite.FranklV22YZLateAllowance136EntireHighCollar
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateAllowance136Middle18To20TopClosed
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore highEdge)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAllowance136EntireHighCollar

def topX : QInterval := ⟨0.18,0.20⟩

theorem topX_mem_smallRateCore {x : ℝ} (X : Holds topX x) : Holds smallRateCore x := by
  norm_num [Holds,topX,smallRateCore,Rat.cast_ofScientific] at X ⊢
  exact ⟨by linarith [X.1],X.2⟩

theorem original_136_middle_small_full_top_A {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds smallRateCore x) (Y : Holds highEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.00005:ℝ)<genuinePaidPair profileA x y w :=
  actual_profileA_entire_high_rate_collar Q X Y Fit

theorem original_136_middle_small_full_top_B {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds smallRateCore x) (Y : Holds highEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w :=
  actual_profileB_entire_high_rate_collar Q X Y Fit

theorem original_136_middle18to20_top_closed_A {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds topX x) (Y : Holds highEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w :=
  (by norm_num : (0:ℝ)<0.00005).trans
    (original_136_middle_small_full_top_A Q (topX_mem_smallRateCore X) Y Fit)

theorem original_136_middle18to20_top_closed_B {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds topX x) (Y : Holds highEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w :=
  (by norm_num : (0:ℝ)<0.0001).trans
    (original_136_middle_small_full_top_B Q (topX_mem_smallRateCore X) Y Fit)

#print axioms original_136_middle18to20_top_closed_A
#print axioms original_136_middle18to20_top_closed_B
end FranklV22YZLateAllowance136Middle18To20TopClosed

