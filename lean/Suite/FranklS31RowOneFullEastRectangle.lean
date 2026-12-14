import Suite.FranklS31RowOneFarEastRectangle
import Suite.FranklS31RowOneJoinedUpperEastRectangle
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_full_east_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.770:ℝ) 0.780)
    (hy : y ∈ Icc (0.9350:ℝ) 0.937)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.9360:ℝ) with L | R
  · exact actual_row1_far_east_rectangle_net hx ⟨hy.1,L⟩ hq
  · exact actual_row1_joined_upper_east_rectangle_net hx ⟨R,hy.2⟩ hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_full_east_rectangle_net
