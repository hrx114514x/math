import Suite.FranklS31RowFourCached
namespace FranklS31RowFourCached
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
theorem cached_larger_certificate :
    adaptiveCached 0.055 0.073 0.960 0.980 11=true := by native_decide

theorem actual_row_four_cached_larger {x y q : ℝ}
    (hx : x∈Icc (0.055:ℝ) 0.073) (hy : y∈Icc (0.960:ℝ) 0.980)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have xx : x∈Icc ((0.055:ℚ):ℝ) ((0.073:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.960:ℚ):ℝ) ((0.980:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact cached_sound 11 (by norm_num) (by norm_num) (by norm_num) xx yy hq cached_larger_certificate

#print axioms actual_row_four_cached_larger

end FranklS31RowFourCached
