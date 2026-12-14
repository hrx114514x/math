import Suite.FranklV22YZLateS30X40To50AllFitted
import Suite.FranklV22YZLateS30Mid5060LowerAndAll

namespace FranklV22YZLateS30MidCompletedLowerAndAll
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateS30X40To50AllFitted
open FranklV22YZLateS30Mid5060LowerAndAll
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x40to58_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.40:ℝ) 0.58) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  rcases le_total x (0.50:ℝ) with E|E
  · exact actual_136_A_x40to50_all_fitted Q ⟨X.1,E⟩ XY Y1 W F
  · exact actual_136_A_mid50_all_fitted Q ⟨E,X.2⟩ XY Y1 W F

theorem actual_136_B_x40to54_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.40:ℝ) 0.54) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  rcases le_total x (0.50:ℝ) with E|E
  · exact actual_136_B_x40to50_all_fitted Q ⟨X.1,E⟩ XY Y1 W F
  · exact actual_136_B_mid50_all_fitted Q ⟨E,X.2⟩ XY Y1 W F

#print axioms actual_136_A_x40to58_all_fitted
#print axioms actual_136_B_x40to54_all_fitted
end FranklV22YZLateS30MidCompletedLowerAndAll
