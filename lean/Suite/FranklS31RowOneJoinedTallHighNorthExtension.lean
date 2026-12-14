import Suite.FranklS31RowOneHighNorthWestCell
import Suite.FranklS31RowOneHighNorthEastCell
import Suite.FranklS31RowOneJoinedTallNorthExtension

namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row1_joined_high_north_strip_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.770)
    (hy : y ∈ Icc (0.938:ℝ) 0.940)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.765:ℝ) with L | R
  · exact actual_row1_high_north_west_cell_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_high_north_east_cell_net ⟨R,hx.2⟩ hy hq

theorem actual_row1_joined_tall_high_north_extension_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.770)
    (hy : y ∈ Icc (0.9350:ℝ) 0.940)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total y (0.938:ℝ) with L | R
  · exact actual_row1_joined_tall_north_extension_net hx ⟨hy.1,L⟩ hq
  · exact actual_row1_joined_high_north_strip_net hx ⟨R,hy.2⟩ hq

end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_tall_high_north_extension_net
