import Suite.FranklS31RowOneJoinedLongStrip
import Suite.FranklS31RowOneJoinedSouthStrip
import Suite.FranklS31RowOneJoinableNorthwestStrip
import Suite.FranklS31RowOneJoinableNortheastStrip
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_north_strip_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.770)
    (hy : y ∈ Icc (0.93565:ℝ) 0.9360)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.760:ℝ) with L | R
  · exact actual_row1_joinable_northwest_strip_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_joinable_northeast_strip_net ⟨R,hx.2⟩ hy hq

theorem actual_row1_extended_outer_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.770)
    (hy : y ∈ Icc (0.9350:ℝ) 0.9360)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.93535:ℝ) with L | R
  · exact actual_row1_joined_south_strip_net hx ⟨hy.1,L⟩ hq
  · rcases le_total y (0.93568:ℝ) with M | U
    · exact actual_row1_joined_long_strip_net hx
        ⟨(by norm_num : (0.93532:ℝ) ≤ 0.93535).trans R,M⟩ hq
    · exact actual_row1_joined_north_strip_net hx
        ⟨(by norm_num : (0.93565:ℝ) ≤ 0.93568).trans U,hy.2⟩ hq
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_extended_outer_rectangle_net
