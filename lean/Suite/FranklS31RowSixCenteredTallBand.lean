import Suite.FranklS31RowSixCenteredJoinedBand
import Suite.FranklS31RowSixCenteredUpperBand

namespace FranklS31RowSixCenteredTallBand
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row_six_centered_tall_band {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.580) (hy : y∈Icc (0.9768:ℝ) 0.9812)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  rcases le_total y (0.9792:ℝ) with L|U
  · exact FranklS31RowSixCenteredJoinedBand.actual_row_six_centered_joined_band hx ⟨hy.1,L⟩ hq
  · exact FranklS31RowSixCenteredUpperBand.actual_row_six_centered_upper_band hx ⟨U,hy.2⟩ hq

end FranklS31RowSixCenteredTallBand
#print axioms FranklS31RowSixCenteredTallBand.actual_row_six_centered_tall_band
