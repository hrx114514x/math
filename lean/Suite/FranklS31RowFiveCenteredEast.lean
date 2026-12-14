import Suite.FranklS31RowFiveCentered
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxHeartbeats 0 in
set_option maxRecDepth 13000 in
theorem east_witness :
    (adaptiveCentered 0.090 0.098 0.970 0.975 14 &&
      adaptiveCentered 0.086 0.098 0.975 0.987 14)=true := by native_decide
theorem actual_row_five_east_new {x y q : ℝ}
    (hq : q∈Icc (0.85248:ℝ) 0.8556)
    (H : (x∈Icc (0.090:ℝ) 0.098 ∧ y∈Icc (0.970:ℝ) 0.975) ∨
      (x∈Icc (0.086:ℝ) 0.098 ∧ y∈Icc (0.975:ℝ) 0.987)) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  have K := east_witness
  simp only [Bool.and_eq_true] at K
  rcases H with ⟨X,Y⟩|⟨X,Y⟩
  · have XX : x∈Icc ((0.090:ℚ):ℝ) ((0.098:ℚ):ℝ) := by norm_num at X ⊢; exact X
    have YY : y∈Icc ((0.970:ℚ):ℝ) ((0.975:ℚ):ℝ) := by norm_num at Y ⊢; exact Y
    exact adaptiveCentered_sound 14 (by norm_num) (by norm_num) (by norm_num) XX YY hq K.1
  · have XX : x∈Icc ((0.086:ℚ):ℝ) ((0.098:ℚ):ℝ) := by norm_num at X ⊢; exact X
    have YY : y∈Icc ((0.975:ℚ):ℝ) ((0.987:ℚ):ℝ) := by norm_num at Y ⊢; exact Y
    exact adaptiveCentered_sound 14 (by norm_num) (by norm_num) (by norm_num) XX YY hq K.2
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_east_new
