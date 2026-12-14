import Suite.FranklS31RowSixCentered

namespace FranklS31RowSixCenteredBand
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowSixCentered (adaptiveOuter adaptive_sound)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem band_checked : adaptiveOuter 0.522 0.550 0.9768 0.9792 6 = true := by native_decide

theorem actual_row_six_centered_band {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.550) (hy : y∈Icc (0.9768:ℝ) 0.9792)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have xx : x∈Icc ((0.522:ℚ):ℝ) ((0.550:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.9768:ℚ):ℝ) ((0.9792:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 6 (by norm_num) (by norm_num) (by norm_num) xx yy hq band_checked

end FranklS31RowSixCenteredBand
#print axioms FranklS31RowSixCenteredBand.actual_row_six_centered_band
