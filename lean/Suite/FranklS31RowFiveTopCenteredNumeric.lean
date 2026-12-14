import Suite.FranklS31RowFiveTopCentered
namespace FranklS31RowFiveTopCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem top_collar_certificate :
    adaptiveX 0.060 0.098 0.995 1 16=true := by native_decide

theorem actual_row_five_xcentered_open_top_collar {x y q : ℝ}
    (hx : x∈Icc (0.060:ℝ) 0.098) (hy : y∈Icc (0.995:ℝ) 1)
    (hy1 : y<1) (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have xx : x∈Icc ((0.060:ℚ):ℝ) ((0.098:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.995:ℚ):ℝ) ((1:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptiveX_sound 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) xx yy hy1 hq top_collar_certificate
end FranklS31RowFiveTopCentered
#print axioms FranklS31RowFiveTopCentered.actual_row_five_xcentered_open_top_collar
