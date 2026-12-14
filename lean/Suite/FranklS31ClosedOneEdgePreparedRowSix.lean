import Suite.FranklS31ClosedOneEdgeOriginalAllFitted

namespace FranklS31ClosedOneEdgePrepared
open Set
open FranklS31ActualClosedOneEdge (all_seven_exact_one_branch_checks)
open FranklS31ActualSmallTail FranklS31ActualCompactEndpointAssembly FranklS31TailNumerics

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem prepared_edge_row_six_checks (right : Bool) :
    preparedEdge (5:Fin 7) right (xCut 5) (qRat right) 18=true := by
  revert right
  native_decide

theorem prepared_edge_row_six_original (right : Bool) {x : ℝ}
    (X : x∈Icc (xCut (5:Fin 7):ℝ) (qRat right:ℝ)) :
    -loss (5:Fin 7)≤actualPair 5 (qRat right:ℝ) x 1-debit 5 :=
  prepared_edge_sound 5 right 18 X (all_seven_exact_one_branch_checks 5) (prepared_edge_row_six_checks right)

theorem row_six_original_all_fitted_y_one {x q : ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Q : q∈Icc (0.85248:ℝ) 0.8556) (Fit : q∈Icc x 1) :
    -loss 5≤actualPair 5 q x 1-debit 5 :=
  edge_endpoints_yield_all_fitted 5 (fun r {_} H => prepared_edge_row_six_original r H) X Q Fit

end FranklS31ClosedOneEdgePrepared
#print axioms FranklS31ClosedOneEdgePrepared.row_six_original_all_fitted_y_one
