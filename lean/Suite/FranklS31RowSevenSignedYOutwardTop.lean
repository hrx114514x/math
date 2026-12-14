import Suite.FranklS31RowSevenSignedYFullQ
import Suite.FranklS31RowSevenCenteredWider

namespace FranklS31RowSevenSignedY
open Real Set FranklS31Directed
open FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowSevenCentered (actual_row_seven_wider_centered_hotspot)

set_option maxRecDepth 15000 in
theorem signed_outward_both_checked :
    (cover true 0.85248 0.4858 0.4862 0.9845 0.9849 12 &&
      cover true 0.8556 0.4858 0.4862 0.9845 0.9849 12)=true := by native_decide

theorem actual_row_seven_outward_top {x y q : ℝ}
    (hx : x∈Icc (0.4858:ℝ) 0.4862) (hy : y∈Icc (0.9845:ℝ) 0.9849)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (6:Fin 7) q x y-exactDebit 0.2900789 := by
  have xx : x∈Icc ((0.4858:ℚ):ℝ) ((0.4862:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.9845:ℚ):ℝ) ((0.9849:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  have hxW : x∈Icc (0.4845:ℝ) 0.4875 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨HL,HH⟩ := Bool.and_eq_true_iff.mp signed_outward_both_checked
  refine actual_full_q_strip_of_signedY 12 (by norm_num) (by norm_num) (by norm_num) xx yy hq HL HH ?_ ?_
  · have T := actual_row_seven_wider_centered_hotspot hxW (y:=0.9845) (q:=0.85248) (by norm_num) (by norm_num)
    norm_num [Rat.cast_ofScientific] at T ⊢
    exact T
  · have T := actual_row_seven_wider_centered_hotspot hxW (y:=0.9845) (q:=0.8556) (by norm_num) (by norm_num)
    norm_num [Rat.cast_ofScientific] at T ⊢
    exact T

end FranklS31RowSevenSignedY
#print axioms FranklS31RowSevenSignedY.actual_row_seven_outward_top
