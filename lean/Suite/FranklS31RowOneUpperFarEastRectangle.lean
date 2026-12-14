import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 1000000 in
theorem upper_far_east_rectangle_check :
    adaptiveOuter 0.775 0.780 0.9360 0.937 10 = true := by native_decide

theorem actual_row1_upper_far_east_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.775:ℝ) 0.780)
    (hy : y ∈ Icc (0.9360:ℝ) 0.937)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  refine adaptiveOuter_actual_sound 10 (a := 0.775) (b := 0.780)
    (c := 0.9360) (d := 0.937) ?_ ?_ ?_ ?_ ?_ hq upper_far_east_rectangle_check
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_upper_far_east_rectangle_net
