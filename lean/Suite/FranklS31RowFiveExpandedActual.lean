import Suite.FranklS31RowFiveNewActual
namespace FranklS31RowFiveNewActual
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem expanded_rectangle_certificate :
    adaptive 0.076 0.086 0.976 0.982 13=true := by native_decide

theorem actual_row_five_expanded_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.076:ℝ) 0.086) (hy : y∈Icc (0.976:ℝ) 0.982)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have xx : x∈Icc ((0.076:ℚ):ℝ) ((0.086:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.976:ℚ):ℝ) ((0.982:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 13 (by norm_num) (by norm_num) (by norm_num) xx yy hq expanded_rectangle_certificate
end FranklS31RowFiveNewActual
#print axioms FranklS31RowFiveNewActual.actual_row_five_expanded_rectangle
