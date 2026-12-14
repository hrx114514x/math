import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 1000000 in
theorem next_north_west_cell_check :
    adaptiveOuter 0.760 0.762 0.937 0.938 8 = true := by native_decide

theorem actual_row1_next_north_west_cell_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.762)
    (hy : y ∈ Icc (0.937:ℝ) 0.938)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  refine adaptiveOuter_actual_sound 8 (a := 0.760) (b := 0.762)
    (c := 0.937) (d := 0.938) ?_ ?_ ?_ ?_ ?_ hq next_north_west_cell_check
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_next_north_west_cell_net
