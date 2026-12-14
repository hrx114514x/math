import Suite.FranklS31RowFiveCentered
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem seam_witness :
    (adaptiveCentered 0.076 0.080 0.975 0.976 12 &&
      adaptiveCentered 0.081 0.086 0.975 0.976 12)=true := by native_decide

theorem actual_row_five_centered_seam {x y q : ℝ}
    (hx : x∈Icc (0.076:ℝ) 0.086) (hy : y∈Icc (0.975:ℝ) 0.976)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have K := seam_witness
  simp only [Bool.and_eq_true] at K
  have Y : y∈Icc ((0.975:ℚ):ℝ) ((0.976:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  by_cases h1 : x≤(0.080:ℝ)
  · have X : x∈Icc ((0.076:ℚ):ℝ) ((0.080:ℚ):ℝ) := by
      norm_num at hx h1 ⊢
      exact ⟨hx.1,h1⟩
    exact adaptiveCentered_sound 12 (by norm_num) (by norm_num) (by norm_num) X Y hq K.1
  · by_cases h2 : x≤(0.081:ℝ)
    · exact FranklS31RowFiveNewActual.actual_row_five_first_rectangle
        ⟨(lt_of_not_ge h1).le,h2⟩ hy hq
    · have X : x∈Icc ((0.081:ℚ):ℝ) ((0.086:ℚ):ℝ) := by
        norm_num at hx h2 ⊢
        exact ⟨h2.le,hx.2⟩
      exact adaptiveCentered_sound 12 (by norm_num) (by norm_num) (by norm_num) X Y hq K.2
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_centered_seam
