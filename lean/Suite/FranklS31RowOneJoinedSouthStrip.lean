import Suite.FranklS31RowOneJoinableSouthwestStrip
import Suite.FranklS31RowOneJoinableSoutheastStrip
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row1_joined_south_strip_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.770)
    (hy : y ∈ Icc (0.9350:ℝ) 0.93535)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.760:ℝ) with L | R
  · exact actual_row1_joinable_southwest_strip_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_joinable_southeast_strip_net ⟨R,hx.2⟩ hy hq
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_south_strip_net
