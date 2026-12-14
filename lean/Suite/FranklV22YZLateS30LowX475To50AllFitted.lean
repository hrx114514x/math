import Suite.FranklV22YZLateS30LowX475To49AllFitted
import Suite.FranklV22YZLateS30LowX49To50AllFitted

namespace FranklV22YZLateS30LowX475To50AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x475to50_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.475:ℝ) 0.50) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  rcases le_total x (0.49:ℝ) with L | R
  · exact FranklV22YZLateS30LowX475To49AllFitted.actual_136_A_x475to49_all_fitted
      Q ⟨X.1,L⟩ XY Y1 W F
  · exact FranklV22YZLateS30LowX49To50AllFitted.actual_136_A_x49to50_all_fitted
      Q ⟨R,X.2⟩ XY Y1 W F
#print axioms actual_136_A_x475to50_all_fitted

theorem actual_136_B_x475to50_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.475:ℝ) 0.50) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  rcases le_total x (0.49:ℝ) with L | R
  · exact FranklV22YZLateS30LowX475To49AllFitted.actual_136_B_x475to49_all_fitted
      Q ⟨X.1,L⟩ XY Y1 W F
  · exact FranklV22YZLateS30LowX49To50AllFitted.actual_136_B_x49to50_all_fitted
      Q ⟨R,X.2⟩ XY Y1 W F
#print axioms actual_136_B_x475to50_all_fitted

end FranklV22YZLateS30LowX475To50AllFitted
