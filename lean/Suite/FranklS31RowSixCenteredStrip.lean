import Suite.FranklS31RowSixCentered

namespace FranklS31RowSixCenteredStrip
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowSixCentered (adaptiveOuter adaptive_sound)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem strip_checked : adaptiveOuter 0.533 0.539 0.9775 0.9785 3 = true := by native_decide

theorem actual_row_six_centered_strip {x y q : ℝ}
    (hx : x∈Icc (0.533:ℝ) 0.539) (hy : y∈Icc (0.9775:ℝ) 0.9785)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have xx : x∈Icc ((0.533:ℚ):ℝ) ((0.539:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.9775:ℚ):ℝ) ((0.9785:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 3 (by norm_num) (by norm_num) (by norm_num) xx yy hq strip_checked

end FranklS31RowSixCenteredStrip
#print axioms FranklS31RowSixCenteredStrip.actual_row_six_centered_strip
