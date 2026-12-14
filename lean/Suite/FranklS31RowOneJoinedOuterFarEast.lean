import Suite.FranklS31RowOneExtendedOuterRectangle
import Suite.FranklS31RowOneFarEastRectangle
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_outer_and_far_east_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.780)
    (hy : y ∈ Icc (0.9350:ℝ) 0.9360)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.770:ℝ) with L | R
  · exact actual_row1_extended_outer_rectangle_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_far_east_rectangle_net ⟨R,hx.2⟩ hy hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_outer_and_far_east_rectangle_net
