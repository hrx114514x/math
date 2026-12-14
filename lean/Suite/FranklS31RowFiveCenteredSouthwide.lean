import Suite.FranklS31RowFiveCentered
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem southwide_centered_certificate :
    adaptiveCentered 0.072 0.090 0.970 0.975 12=true := by native_decide

theorem actual_row_five_centered_southwide {x y q : ℝ}
    (hx : x∈Icc (0.072:ℝ) 0.090) (hy : y∈Icc (0.970:ℝ) 0.975)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have xx : x∈Icc ((0.072:ℚ):ℝ) ((0.090:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.970:ℚ):ℝ) ((0.975:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptiveCentered_sound 12 (by norm_num) (by norm_num) (by norm_num) xx yy hq southwide_centered_certificate
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_centered_southwide
