import Suite.FranklS31ClosedOneEdgePreparedRowOne

namespace FranklS31ClosedOneEdgePrepared
open Set
open FranklS31ActualSmallTail FranklS31ActualCompactEndpointAssembly FranklS31TailNumerics

theorem edge_endpoints_yield_all_fitted (j : Fin 7)
    (Edge : ∀ (right : Bool) {x : ℝ}, x∈Icc (xCut j:ℝ) (qRat right:ℝ) →
      -loss j≤actualPair j (qRat right:ℝ) x 1-debit j)
    {x q : ℝ} (X : x∈Ioc (0:ℝ) 1) (Q : q∈Icc (0.85248:ℝ) 0.8556)
    (Fit : q∈Icc x 1) :
    -loss j≤actualPair j q x 1-debit j := by
  by_cases S : x≤(xCut j:ℝ)
  · exact actual_all_seven_full_fitted_small_rate_tail_net j ⟨X.1,S⟩
      ⟨Q.1.trans Fit.2,le_rfl⟩ Q Fit.2
  · have Test (right : Bool) (p : (qRat right:ℝ)∈Icc x 1) :
        -loss j≤actualPair j (qRat right:ℝ) x 1-debit j := Edge right ⟨le_of_lt (lt_of_not_ge S),p.1⟩
    exact compact_endpoint_coverage_yields_original_all_q X ⟨zero_lt_one,le_rfl⟩ Q Fit
      (by simpa [qRat] using Test false) (by simpa [qRat] using Test true)

theorem row_one_original_all_fitted_y_one {x q : ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Q : q∈Icc (0.85248:ℝ) 0.8556) (Fit : q∈Icc x 1) :
    -loss 0≤actualPair 0 q x 1-debit 0 :=
  edge_endpoints_yield_all_fitted 0 (fun r {_} H => prepared_edge_row_one_original r H) X Q Fit

end FranklS31ClosedOneEdgePrepared
#print axioms FranklS31ClosedOneEdgePrepared.edge_endpoints_yield_all_fitted
#print axioms FranklS31ClosedOneEdgePrepared.row_one_original_all_fitted_y_one
