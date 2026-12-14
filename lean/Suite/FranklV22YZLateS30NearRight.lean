import Suite.FranklV22YZLateAllowance136NearDiagonal
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateS30NearRight
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateAllowance136NearDiagonal
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateFirstOuterConfig (compareM)

def nearRightXB : QInterval := ⟨0.85,0.8595⟩

set_option maxRecDepth 9000 in
theorem right_near_B_x_numeric : singletonBand profileB 0 8 nearRightXB = true := by
  native_decide

theorem actual_right_near_A {x y w : ℝ}
    (X : x∈Icc (0.85:ℝ) 0.85225) (Y : y∈Icc (0.85:ℝ) 0.875)
    (W : w∈Icc (0:ℝ) 1) : 0<genuinePaidPair profileA x y w := by
  have HX : Holds nearYA x := by
    simp only [Holds,nearYA,Rat.cast_ofScientific]
    exact ⟨X.1,by linarith only [X.2]⟩
  have HY : Holds nearYA y := by
    simpa only [Holds,nearYA,Rat.cast_ofScientific] using Y
  exact original_near_pair_checked 8
    (by norm_num [profileA,Rat.cast_ofScientific])
    (by norm_num [profileA,compareM,Rat.cast_ofScientific])
    HX HY ⟨by linarith only [X.1],by linarith only [X.2]⟩
    ⟨by linarith only [Y.1],by linarith only [Y.2]⟩ W
    nearA_y_numeric nearA_y_numeric

theorem actual_right_near_B {x y w : ℝ}
    (X : x∈Icc (0.85:ℝ) 0.8595) (Y : y∈Icc (0.856:ℝ) 0.885)
    (W : w∈Icc (0:ℝ) 1) : 0<genuinePaidPair profileB x y w := by
  have HX : Holds nearRightXB x := by
    simpa only [Holds,nearRightXB,Rat.cast_ofScientific] using X
  have HY : Holds nearYB y := by
    simpa only [Holds,nearYB,Rat.cast_ofScientific] using Y
  exact original_near_pair_checked 8
    (by norm_num [profileB,Rat.cast_ofScientific])
    (by norm_num [profileB,compareM,Rat.cast_ofScientific])
    HX HY ⟨by linarith only [X.1],by linarith only [X.2]⟩
    ⟨by linarith only [Y.1],by linarith only [Y.2]⟩ W
    right_near_B_x_numeric nearB_y_numeric

end FranklV22YZLateS30NearRight
#print axioms FranklV22YZLateS30NearRight.actual_right_near_A
#print axioms FranklV22YZLateS30NearRight.actual_right_near_B

