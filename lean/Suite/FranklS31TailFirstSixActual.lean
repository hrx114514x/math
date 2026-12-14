import Suite.FranklS31TailFirstFiveActual
import Suite.FranklS31TailRowSixActualEndpoint

namespace FranklS31ActualSmallTail
open Set
open FranklS31TailNumerics FranklS31SevenSingleton FranklS31AllOriginalRankDebits
open FranklS31OriginalDebitDifference

theorem actual_first_six_full_fitted_small_rate_tail_net (j : Fin 7) (hj : j.val<6)
    {x y q : ℝ} (hx : x∈Ioc (0:ℝ) (xCut j:ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (hqy : q≤y) :
    -((stripe j).debitAllowance:ℝ)≤actualPair j q x y-
      exactDebit ((originalSeven j).κ:ℝ) := by
  by_cases H : j.val<5
  · exact actual_first_five_full_fitted_small_rate_tail_net j H hx hy hq hqy
  · have e : j=(5:Fin 7) := Fin.ext (by change j.val=5; omega)
    subst j
    exact actual_row6_full_fitted_small_rate_tail_net hx hy hq hqy

end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.actual_first_six_full_fitted_small_rate_tail_net
