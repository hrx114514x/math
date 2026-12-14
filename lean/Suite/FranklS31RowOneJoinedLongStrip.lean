import Suite.FranklS31RowOneJoinableWestStrip
import Suite.FranklS31RowOneJoinableWestStripExtension
import Suite.FranklS31RowOneJoinableWestStripLow
import Suite.FranklS31RowOneJoinableEastStrip
namespace FranklS31RowOneOuterBox
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row1_joined_west_strips_net {x y q : ℝ}
    (hx : x ∈ Icc (0.760:ℝ) 0.7645)
    (hy : y ∈ Icc (0.93532:ℝ) 0.93568)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.7637:ℝ) with L | R
  · exact actual_row1_joinable_west_strip_extension_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_joinable_west_strip_net ⟨(by norm_num : (0.7636:ℝ) ≤ 0.7637).trans R,hx.2⟩ hy hq
theorem actual_row1_joined_all_west_strips_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.7645)
    (hy : y ∈ Icc (0.93532:ℝ) 0.93568)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.7601:ℝ) with L | R
  · exact actual_row1_joinable_west_strip_low_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_joined_west_strips_net ⟨(by norm_num : (0.760:ℝ) ≤ 0.7601).trans R,hx.2⟩ hy hq
theorem actual_row1_joined_long_strip_net {x y q : ℝ}
    (hx : x ∈ Icc (0.750:ℝ) 0.770)
    (hy : y ∈ Icc (0.93532:ℝ) 0.93568)
    (hq : q ∈ Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ actualPair 0 q x y - exactDebit 0.1329314 := by
  rcases le_total x (0.7645:ℝ) with L | R
  · exact actual_row1_joined_all_west_strips_net ⟨hx.1,L⟩ hy hq
  · exact actual_row1_joinable_east_strip_net ⟨(by norm_num : (0.7644:ℝ) ≤ 0.7645).trans R,hx.2⟩ hy hq
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_long_strip_net
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_all_west_strips_net
#print axioms FranklS31RowOneOuterBox.actual_row1_joined_west_strips_net
