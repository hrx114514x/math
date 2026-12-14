import Suite.FranklS31RowFourMixedCentered

namespace FranklS31RowFourMixedCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxRecDepth 16000 in
theorem centered_broad_checked : adaptiveOuter 0.657 0.666 0.958 0.967 8=true := by native_decide

theorem actual_row_four_centered_broad_hotspot {x y q : ℝ}
    (hx : x∈Icc (0.657:ℝ) 0.666) (hy : y∈Icc (0.958:ℝ) 0.967)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have xx : x∈Icc ((0.657:ℚ):ℝ) ((0.666:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.958:ℚ):ℝ) ((0.967:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 8 (by norm_num) (by norm_num) (by norm_num) xx yy hq centered_broad_checked

end FranklS31RowFourMixedCentered
#print axioms FranklS31RowFourMixedCentered.actual_row_four_centered_broad_hotspot
