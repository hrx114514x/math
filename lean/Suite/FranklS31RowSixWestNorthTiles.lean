import Suite.FranklS31RowSixCentered
namespace FranklS31RowSixWestNorthTiles
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowSixCentered (adaptiveOuter adaptive_sound)

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem tileWestChecked : adaptiveOuter 0.522 0.530 0.9812 0.9821 7=true := by native_decide
theorem tileMiddleChecked : adaptiveOuter 0.530 0.537 0.9812 0.9821 7=true := by native_decide
theorem tileEastChecked : adaptiveOuter 0.537 0.545 0.9812 0.9821 7=true := by native_decide

theorem actual_row_six_west_north_first_tiles {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.545) (hy : y∈Icc (0.9812:ℝ) 0.9821)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have yy : y∈Icc ((0.9812:ℚ):ℝ) ((0.9821:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  rcases le_total x (0.530:ℝ) with L | R
  · have xx : x∈Icc ((0.522:ℚ):ℝ) ((0.530:ℚ):ℝ) := by
      have H : x∈Icc (0.522:ℝ) 0.530 := ⟨hx.1,L⟩
      norm_num at H ⊢; exact H
    exact adaptive_sound 7 (by norm_num) (by norm_num) (by norm_num) xx yy hq tileWestChecked
  rcases le_total x (0.537:ℝ) with L | R'
  · have xx : x∈Icc ((0.530:ℚ):ℝ) ((0.537:ℚ):ℝ) := by
      have H : x∈Icc (0.530:ℝ) 0.537 := ⟨R,L⟩
      norm_num at H ⊢; exact H
    exact adaptive_sound 7 (by norm_num) (by norm_num) (by norm_num) xx yy hq tileMiddleChecked
  · have xx : x∈Icc ((0.537:ℚ):ℝ) ((0.545:ℚ):ℝ) := by
      have H : x∈Icc (0.537:ℝ) 0.545 := ⟨R',hx.2⟩
      norm_num at H ⊢; exact H
    exact adaptive_sound 7 (by norm_num) (by norm_num) (by norm_num) xx yy hq tileEastChecked

end FranklS31RowSixWestNorthTiles
#print axioms FranklS31RowSixWestNorthTiles.actual_row_six_west_north_first_tiles
