import Suite.FranklS31RowOneRightOuterNorthLowCell
import Suite.FranklS31RowOneRightOuterNorthHighInner
import Suite.FranklS31RowOneRightOuterNorthHighOuterCell
import Suite.FranklS31RowOneJoinedTallHighNorthExtension
import Suite.FranklS31RowOneJoinedTallRectangle

namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_right_outer_north_net {x y q : ℝ}
    (hx : x ∈ Icc (0.770:ℝ) 0.780)
    (hy : y ∈ Icc (0.937:ℝ) 0.940)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.938:ℝ) with L | R
  · exact actual_row1_right_outer_north_low_cell_net hx ⟨hy.1,L⟩ hq
  · rcases le_total x (0.775:ℝ) with I | O
    · exact actual_row1_right_outer_north_high_inner_cell_net ⟨hx.1,I⟩ ⟨R,hy.2⟩ hq
    · exact actual_row1_right_outer_north_high_outer_cell_net ⟨O,hx.2⟩ ⟨R,hy.2⟩ hq

theorem actual_row1_joined_tall_north_union_net {x y q : ℝ}
    (hxy : (x ∈ Icc (0.750:ℝ) 0.780 ∧ y ∈ Icc (0.9350:ℝ) 0.937) ∨
      (x ∈ Icc (0.760:ℝ) 0.780 ∧ y ∈ Icc (0.937:ℝ) 0.940))
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact actual_row1_joined_tall_rectangle_net hx hy hq
  · rcases le_total x (0.770:ℝ) with L | R
    · exact actual_row1_joined_tall_high_north_extension_net ⟨hx.1,L⟩
        ⟨(by norm_num : (0.9350:ℝ) ≤ 0.937).trans hy.1,hy.2⟩ hq
    · exact actual_row1_joined_right_outer_north_net ⟨R,hx.2⟩ hy hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_tall_north_union_net
