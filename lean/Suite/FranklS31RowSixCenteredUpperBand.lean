import Suite.FranklS31RowSixCentered

namespace FranklS31RowSixCenteredUpperBand
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowSixCentered (adaptiveOuter adaptive_sound)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem four_checks :
    (adaptiveOuter 0.522 0.5365 0.9792 0.9812 5 &&
     adaptiveOuter 0.5365 0.551 0.9792 0.9812 5 &&
     adaptiveOuter 0.551 0.5655 0.9792 0.9812 5 &&
     adaptiveOuter 0.5655 0.580 0.9792 0.9812 5) = true := by native_decide

theorem actual_row_six_centered_upper_band {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.580) (hy : y∈Icc (0.9792:ℝ) 0.9812)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have H := four_checks
  simp only [Bool.and_eq_true] at H
  have yy : y∈Icc ((0.9792:ℚ):ℝ) ((0.9812:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  rcases le_total x (0.5365:ℝ) with L | h1
  · have xx : x∈Icc ((0.522:ℚ):ℝ) ((0.5365:ℚ):ℝ) := by
      have h : x∈Icc (0.522:ℝ) 0.5365 := ⟨hx.1,L⟩
      norm_num at h ⊢; exact h
    exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq H.1.1.1
  rcases le_total x (0.551:ℝ) with L | h2
  · have xx : x∈Icc ((0.5365:ℚ):ℝ) ((0.551:ℚ):ℝ) := by
      have h : x∈Icc (0.5365:ℝ) 0.551 := ⟨h1,L⟩
      norm_num at h ⊢; exact h
    exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq H.1.1.2
  rcases le_total x (0.5655:ℝ) with L | h3
  · have xx : x∈Icc ((0.551:ℚ):ℝ) ((0.5655:ℚ):ℝ) := by
      have h : x∈Icc (0.551:ℝ) 0.5655 := ⟨h2,L⟩
      norm_num at h ⊢; exact h
    exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq H.1.2
  · have xx : x∈Icc ((0.5655:ℚ):ℝ) ((0.580:ℚ):ℝ) := by
      have h : x∈Icc (0.5655:ℝ) 0.580 := ⟨h3,hx.2⟩
      norm_num at h ⊢; exact h
    exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq H.2

end FranklS31RowSixCenteredUpperBand
#print axioms FranklS31RowSixCenteredUpperBand.actual_row_six_centered_upper_band
