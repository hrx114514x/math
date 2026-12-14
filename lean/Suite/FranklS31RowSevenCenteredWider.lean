import Suite.FranklS31RowSevenCentered

namespace FranklS31RowSevenCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxRecDepth 16000 in
theorem wider_centered_checked : adaptiveOuter 0.4845 0.4875 0.9815 0.9845 9=true := by native_decide

theorem actual_row_seven_wider_centered_hotspot {x y q : ℝ}
    (hx : x∈Icc (0.4845:ℝ) 0.4875) (hy : y∈Icc (0.9815:ℝ) 0.9845)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (6:Fin 7) q x y-exactDebit 0.2900789 := by
  have xx : x∈Icc ((0.4845:ℚ):ℝ) ((0.4875:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.9815:ℚ):ℝ) ((0.9845:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 9 (by norm_num) (by norm_num) (by norm_num) xx yy hq wider_centered_checked

end FranklS31RowSevenCentered
#print axioms FranklS31RowSevenCentered.actual_row_seven_wider_centered_hotspot
