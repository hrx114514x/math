import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 1000000 in
theorem right_outer_north_high_inner_cell_check :
    adaptiveOuter 0.770 0.775 0.938 0.940 12 = true := by native_decide

theorem actual_row1_right_outer_north_high_inner_cell_net {x y q : ℝ}
    (hx : x ∈ Icc (0.770:ℝ) 0.775)
    (hy : y ∈ Icc (0.938:ℝ) 0.940)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  refine adaptiveOuter_actual_sound 12 (a := 0.770) (b := 0.775)
    (c := 0.938) (d := 0.940) ?_ ?_ ?_ ?_ ?_ hq right_outer_north_high_inner_cell_check
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_right_outer_north_high_inner_cell_net
