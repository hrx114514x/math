import Suite.FranklS31RowFiveClosedTop
namespace FranklS31RowFiveClosedTop
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem top_endpoint_certificate :
    adaptiveTop 0.060 0.098 1 1 16=true := by native_decide

theorem actual_row_five_closed_top_endpoint {x y q : ℝ}
    (hx : x∈Icc (0.060:ℝ) 0.098) (hy : y∈Icc (1:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have xx : x∈Icc ((0.060:ℚ):ℝ) ((0.098:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((1:ℚ):ℝ) ((1:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptiveTop_sound 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) xx yy hq top_endpoint_certificate
end FranklS31RowFiveClosedTop
#print axioms FranklS31RowFiveClosedTop.actual_row_five_closed_top_endpoint
