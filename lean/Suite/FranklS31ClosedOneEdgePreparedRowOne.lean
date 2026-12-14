import Suite.FranklS31ClosedOneEdgePrepared
namespace FranklS31ClosedOneEdgePrepared
open Set
open FranklS31ActualClosedOneEdge (all_seven_exact_one_branch_checks)
open FranklS31ActualSmallTail FranklS31ActualCompactEndpointAssembly FranklS31TailNumerics
set_option maxRecDepth 20000 in
theorem prepared_edge_row_one_checks (right : Bool) :
    preparedEdge (0:Fin 7) right (xCut 0) (qRat right) 18=true := by
  revert right
  native_decide
theorem prepared_edge_row_one_original (right : Bool) {x : ℝ}
    (X : x∈Icc (xCut (0:Fin 7):ℝ) (qRat right:ℝ)) :
    -loss (0:Fin 7)≤actualPair 0 (qRat right:ℝ) x 1-debit 0 :=
  prepared_edge_sound 0 right 18 X (all_seven_exact_one_branch_checks 0) (prepared_edge_row_one_checks right)
end FranklS31ClosedOneEdgePrepared
#print axioms FranklS31ClosedOneEdgePrepared.prepared_edge_row_one_original
