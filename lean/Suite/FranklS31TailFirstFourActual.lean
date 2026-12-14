import Suite.FranklS31TailRowTwoActualEndpoint
import Suite.FranklS31TailRowThreeActualEndpoint
import Suite.FranklS31TailRowFourActualEndpoint
import Suite.FranklS31TailNumerics

namespace FranklS31ActualSmallTail
open Set
open FranklS31TailNumerics FranklS31SevenSingleton FranklS31AllOriginalRankDebits
open FranklS31OriginalDebitDifference

/-- This joins the four proved actual source-score rows. No interval
certificate is evaluated here. -/
theorem actual_first_four_full_fitted_small_rate_tail_net (j : Fin 7) (hj : j.val<4)
    {x y q : ℝ} (hx : x∈Ioc (0:ℝ) (xCut j:ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (hqy : q≤y) :
    -((stripe j).debitAllowance:ℝ)≤actualPair j q x y-
      exactDebit ((originalSeven j).κ:ℝ) := by
  fin_cases j
  · exact actual_row1_full_fitted_small_rate_tail_net hx hy hq hqy
  · exact actual_row2_full_fitted_small_rate_tail_net hx hy hq hqy
  · exact actual_row3_full_fitted_small_rate_tail_net hx hy hq hqy
  · exact actual_row4_full_fitted_small_rate_tail_net hx hy hq hqy
  all_goals (dsimp at hj; omega)

end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.actual_first_four_full_fitted_small_rate_tail_net
