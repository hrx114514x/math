import Suite.FranklS31RowSixCenteredBand
import Suite.FranklS31RowSixCenteredRightBand

namespace FranklS31RowSixCenteredJoinedBand
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row_six_centered_joined_band {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.580) (hy : y∈Icc (0.9768:ℝ) 0.9792)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  rcases le_total x (0.550:ℝ) with L | U
  · exact FranklS31RowSixCenteredBand.actual_row_six_centered_band ⟨hx.1,L⟩ hy hq
  · exact FranklS31RowSixCenteredRightBand.actual_row_six_centered_right_band ⟨U,hx.2⟩ hy hq

end FranklS31RowSixCenteredJoinedBand
#print axioms FranklS31RowSixCenteredJoinedBand.actual_row_six_centered_joined_band
