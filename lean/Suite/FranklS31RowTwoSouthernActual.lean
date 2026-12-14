import Suite.FranklS31RowTwoNewActual
namespace FranklS31RowTwoNewActual
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem southern_rectangle_certificate :
    adaptive 0.008 0.025 0.960 0.966 15=true := by native_decide

theorem actual_row_two_southern_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.008:ℝ) 0.025) (hy : y∈Icc (0.960:ℝ) 0.966)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (1:Fin 7) q x y-exactDebit 0.1687919 := by
  have xx : x∈Icc ((0.008:ℚ):ℝ) ((0.025:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.960:ℚ):ℝ) ((0.966:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 15 (by norm_num) (by norm_num) (by norm_num) xx yy hq southern_rectangle_certificate
end FranklS31RowTwoNewActual
#print axioms FranklS31RowTwoNewActual.actual_row_two_southern_rectangle
