import Suite.FranklS31TailUniformTransfer
import Suite.FranklS31RowSixLeftTail
import Suite.FranklS31RowSixRightTail
import Suite.FranklS31TailNumerics

namespace FranklS31ActualSmallTail
open Set Real
open FranklS31Directed FranklS31SevenSingleton
open FranklS31TailNumerics FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference

theorem actual_row6_endpoint_small_rate_tail_net (right : Bool) {x y : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (5:Fin 7):ℝ))
    (hy : y∈Icc (qRat right:ℝ) 1) :
    -((stripe (5:Fin 7)).debitAllowance:ℝ)≤actualPair (5:Fin 7) (qRat right:ℝ) x y-
      exactDebit ((originalSeven (5:Fin 7)).κ:ℝ) := by
  apply actual_uniform_endpoint_small_rate_tail_net 5 right hx hy
  cases right
  · apply actual_row6_left_tail_closed
    norm_num [qRat] at hy ⊢
    exact hy
  · apply actual_row6_right_tail_closed
    norm_num [qRat] at hy ⊢
    exact hy

theorem actual_row6_full_fitted_small_rate_tail_net {x y q : ℝ}
    (hx : x∈Ioc (0:ℝ) (xCut (5:Fin 7):ℝ))
    (hy : y∈Icc (0.85248:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (hqy : q≤y) :
    -((stripe (5:Fin 7)).debitAllowance:ℝ)≤actualPair (5:Fin 7) q x y-
      exactDebit ((originalSeven (5:Fin 7)).κ:ℝ) := by
  apply actual_uniform_full_fitted_small_rate_tail_net 5 hx hy hq hqy
  · exact actual_row6_left_tail_closed hy
  · intro high
    exact actual_row6_right_tail_closed ⟨high,hy.2⟩

end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.actual_row6_endpoint_small_rate_tail_net
#print axioms FranklS31ActualSmallTail.actual_row6_full_fitted_small_rate_tail_net
