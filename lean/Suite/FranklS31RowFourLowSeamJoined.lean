import Suite.FranklS31RowFourCorrectedWest
import Suite.FranklS31RowFourLowSeamCentered
namespace FranklS31RowFourLowSeamJoined
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

theorem actual_row_four_low_seam_joined {x y q : ℝ}
    (X : x∈Icc (0.205:ℝ) 0.2190) (Y : y∈Icc (0.966:ℝ) 0.970)
    (Q : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  rcases le_total x (0.2145:ℝ) with L|R
  · exact FranklS31RowFourCorrectedWest.actual_row_four_corrected_west_box ⟨X.1,L⟩ Y Q
  · exact FranklS31RowFourLowSeamCentered.actual_row_four_cross_seam_box ⟨R,X.2⟩ Y Q

end FranklS31RowFourLowSeamJoined
#print axioms FranklS31RowFourLowSeamJoined.actual_row_four_low_seam_joined
