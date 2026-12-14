import Suite.FranklS31RowOneLeftOuterNorthRectangle
import Suite.FranklS31RowOneRightOuterNorthUnion

namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_full_north_rectangle_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.780)
    (hy : y ∈ Icc (0.9350:ℝ) 0.940)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.937:ℝ) with L | H
  · exact actual_row1_joined_tall_north_union_net (Or.inl ⟨hx,hy.1,L⟩) hq
  · rcases le_total x (0.760:ℝ) with W | E
    · exact actual_row1_left_outer_north_rectangle_net ⟨hx.1,W⟩ ⟨H,hy.2⟩ hq
    · exact actual_row1_joined_tall_north_union_net (Or.inr ⟨⟨E,hx.2⟩,H,hy.2⟩) hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_full_north_rectangle_net
