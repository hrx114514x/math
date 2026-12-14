import Suite.FranklS31RowSixCentered

namespace FranklS31RowSixCenteredRightBand
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowSixCentered (adaptiveOuter adaptive_sound)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem split_checked :
    (adaptiveOuter 0.550 0.565 0.9768 0.9792 5 &&
     adaptiveOuter 0.565 0.580 0.9768 0.9792 5) = true := by native_decide

theorem actual_row_six_centered_right_band {x y q : ℝ}
    (hx : x∈Icc (0.550:ℝ) 0.580) (hy : y∈Icc (0.9768:ℝ) 0.9792)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have H := split_checked
  simp only [Bool.and_eq_true] at H
  have yy : y∈Icc ((0.9768:ℚ):ℝ) ((0.9792:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  rcases le_total x (0.565:ℝ) with L | U
  · have xx : x∈Icc ((0.550:ℚ):ℝ) ((0.565:ℚ):ℝ) := by
      have h : x∈Icc (0.550:ℝ) 0.565 := ⟨hx.1,L⟩
      norm_num at h ⊢
      exact h
    exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq H.1
  · have xx : x∈Icc ((0.565:ℚ):ℝ) ((0.580:ℚ):ℝ) := by
      have h : x∈Icc (0.565:ℝ) 0.580 := ⟨U,hx.2⟩
      norm_num at h ⊢
      exact h
    exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq H.2

end FranklS31RowSixCenteredRightBand
#print axioms FranklS31RowSixCenteredRightBand.split_checked
#print axioms FranklS31RowSixCenteredRightBand.actual_row_six_centered_right_band
