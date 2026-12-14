import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row1_joinable_west_strip_extension_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.7637)
    (hy : y ∈ Icc (0.93532:ℝ) 0.93568)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  have ok : adaptiveOuter 0.760 0.7637 0.93532 0.93568 7 = true := by native_decide
  refine adaptiveOuter_actual_sound 7 (a := 0.760) (b := 0.7637)
    (c := 0.93532) (d := 0.93568) ?_ ?_ ?_ ?_ ?_ hq ok
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joinable_west_strip_extension_net
