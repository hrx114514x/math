import Suite.FranklS31RowOneNextNorthWestCell
import Suite.FranklS31RowOneNextNorthMiddleCell
import Suite.FranklS31RowOneNextNorthEastCell
import Suite.FranklS31RowOneJoinedTallRectangle

namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_next_north_strip_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.770)
    (hy : y ∈ Icc (0.937:ℝ) 0.938)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.762:ℝ) with L | R
  · exact actual_row1_next_north_west_cell_net ⟨hx.1,L⟩ hy hq
  · rcases le_total x (0.766:ℝ) with M | U
    · exact actual_row1_next_north_middle_cell_net ⟨R,M⟩ hy hq
    · exact actual_row1_next_north_east_cell_net ⟨U,hx.2⟩ hy hq

theorem actual_row1_joined_tall_north_extension_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.770)
    (hy : y ∈ Icc (0.9350:ℝ) 0.938)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.937:ℝ) with L | R
  · exact actual_row1_joined_tall_rectangle_net
      ⟨(by norm_num : (0.750:ℝ) ≤ 0.760).trans hx.1,
        hx.2.trans (by norm_num : (0.770:ℝ) ≤ 0.780)⟩ ⟨hy.1,L⟩ hq
  · exact actual_row1_joined_next_north_strip_net hx ⟨R,hy.2⟩ hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_tall_north_extension_net
