import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 1000000 in
theorem lower_west_adjacent_rectangle_check :
    adaptiveOuter 0.750 0.752 0.934 0.935 9 = true := by native_decide

theorem actual_row1_lower_west_adjacent_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.752)
    (hy : y ∈ Icc (0.934:ℝ) 0.935)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  refine adaptiveOuter_actual_sound 9 (a := 0.750) (b := 0.752)
    (c := 0.934) (d := 0.935) ?_ ?_ ?_ ?_ ?_ hq lower_west_adjacent_rectangle_check
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_lower_west_adjacent_rectangle_net
