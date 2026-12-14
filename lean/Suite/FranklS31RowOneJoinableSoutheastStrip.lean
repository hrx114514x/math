import Suite.FranklS31RowOneOuterAdaptive
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row1_joinable_southeast_strip_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.770)
    (hy : y ∈ Icc (0.9350:ℝ) 0.93535)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  have ok : adaptiveOuter 0.760 0.770 0.9350 0.93535 10 = true := by native_decide
  refine adaptiveOuter_actual_sound 10 (a := 0.760) (b := 0.770)
    (c := 0.9350) (d := 0.93535) ?_ ?_ ?_ ?_ ?_ hq ok
  · norm_num
  · norm_num
  · norm_num
  · norm_num at hx ⊢; exact hx
  · norm_num at hy ⊢; exact hy
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joinable_southeast_strip_net
