import Suite.FranklS31RowFiveCentered
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem northern_extension_centered_certificate :
    adaptiveCentered 0.060 0.098 0.987 0.995 16=true := by native_decide

theorem actual_row_five_centered_northern_extension {x y q : ℝ}
    (hx : x∈Icc (0.060:ℝ) 0.098) (hy : y∈Icc (0.987:ℝ) 0.995)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have xx : x∈Icc ((0.060:ℚ):ℝ) ((0.098:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.987:ℚ):ℝ) ((0.995:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptiveCentered_sound 16 (by norm_num) (by norm_num) (by norm_num) xx yy hq northern_extension_centered_certificate
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_centered_northern_extension
