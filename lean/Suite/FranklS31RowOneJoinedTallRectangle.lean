import Suite.FranklS31RowOneJoinedOuterFarEast
import Suite.FranklS31RowOneUpperWestRectangle
import Suite.FranklS31RowOneUpperMiddleRectangle
import Suite.FranklS31RowOneJoinedUpperEastRectangle
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_upper_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.780)
    (hy : y ∈ Icc (0.9360:ℝ) 0.937)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.760:ℝ) with L | R
  · exact actual_row1_upper_west_rectangle_net ⟨hx.1,L⟩ hy hq
  · rcases le_total x (0.770:ℝ) with M | U
    · exact actual_row1_upper_middle_rectangle_net ⟨R,M⟩ hy hq
    · exact actual_row1_joined_upper_east_rectangle_net ⟨U,hx.2⟩ hy hq

theorem actual_row1_joined_tall_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.780)
    (hy : y ∈ Icc (0.9350:ℝ) 0.937)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.9360:ℝ) with L | R
  · exact actual_row1_joined_outer_and_far_east_rectangle_net hx ⟨hy.1,L⟩ hq
  · exact actual_row1_joined_upper_rectangle_net hx ⟨R,hy.2⟩ hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_tall_rectangle_net
