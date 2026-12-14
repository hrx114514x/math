import Suite.FranklS31RowTwoNewActual
namespace FranklS31RowTwoNewActual
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem expanded_rectangle_certificate :
    adaptive 0.013 0.018 0.966 0.975 13=true := by native_decide

theorem actual_row_two_expanded_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.013:ℝ) 0.018) (hy : y∈Icc (0.966:ℝ) 0.975)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (1:Fin 7) q x y-exactDebit 0.1687919 := by
  have xx : x∈Icc ((0.013:ℚ):ℝ) ((0.018:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.966:ℚ):ℝ) ((0.975:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 13 (by norm_num) (by norm_num) (by norm_num) xx yy hq expanded_rectangle_certificate
end FranklS31RowTwoNewActual
#print axioms FranklS31RowTwoNewActual.actual_row_two_expanded_rectangle
