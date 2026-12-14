import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 1000000 in
theorem high_north_west_cell_check :
    adaptiveOuter 0.760 0.765 0.938 0.940 12 = true := by native_decide

theorem actual_row1_high_north_west_cell_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.765)
    (hy : y ∈ Icc (0.938:ℝ) 0.940)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  refine adaptiveOuter_actual_sound 12 (a := 0.760) (b := 0.765)
    (c := 0.938) (d := 0.940) ?_ ?_ ?_ ?_ ?_ hq high_north_west_cell_check
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_high_north_west_cell_net
