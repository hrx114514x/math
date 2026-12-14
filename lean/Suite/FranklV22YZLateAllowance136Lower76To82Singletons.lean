import Suite.FranklV22YZLateAllowance136NearDiagonal
import Suite.FranklV22YZLateFastCompactCover

namespace FranklV22YZLateAllowance136Lower76To82Singletons
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (singletonBand)
open FranklV22YZLateAllowance136NearDiagonal
  (nearYA nearYB nearA_y_numeric nearB_y_numeric original_near_pair_checked)
open FranklV22YZLateFirstOuterConfig (compareM)
open FranklV22YZLateFastCompactCover (genuinePaidPair)

def xBand : QInterval := ⟨0.76,0.82⟩

private theorem x_unit {x : ℝ} (X : Holds xBand x) : x∈Ioc (0:ℝ) 1 := by
  norm_num [Holds,xBand,Rat.cast_ofScientific] at X
  exact ⟨by linarith [X.1],by linarith [X.2]⟩

set_option maxRecDepth 12000 in
theorem native_A_x : singletonBand profileA 0 9 xBand=true := by native_decide
set_option maxRecDepth 12000 in
theorem native_B_x : singletonBand profileB 0 9 xBand=true := by native_decide

theorem actual_136_A_lower_76_to82_unfitted {x y w : ℝ}
    (X : Holds xBand x) (Y : Holds nearYA y) (W : w∈Icc (0:ℝ) 1) :
    0<genuinePaidPair profileA x y w := by
  have Y' := Y
  norm_num [Holds,nearYA,Rat.cast_ofScientific] at Y'
  have YY : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have H : singletonBand profileA 0 9 nearYA=true := by
    native_decide
  exact original_near_pair_checked 9 (by norm_num [profileA,Rat.cast_ofScientific])
    (by norm_num [profileA,compareM,Rat.cast_ofScientific])
    X Y (x_unit X) YY W native_A_x H

theorem actual_136_B_lower_76_to82_unfitted {x y w : ℝ}
    (X : Holds xBand x) (Y : Holds nearYB y) (W : w∈Icc (0:ℝ) 1) :
    0<genuinePaidPair profileB x y w := by
  have Y' := Y
  norm_num [Holds,nearYB,Rat.cast_ofScientific] at Y'
  have YY : y∈Ioc (0:ℝ) 1 := ⟨by linarith [Y'.1],by linarith [Y'.2]⟩
  have H : singletonBand profileB 0 9 nearYB=true := by
    native_decide
  exact original_near_pair_checked 9 (by norm_num [profileB,Rat.cast_ofScientific])
    (by norm_num [profileB,compareM,Rat.cast_ofScientific])
    X Y (x_unit X) YY W native_B_x H

#print axioms actual_136_A_lower_76_to82_unfitted
#print axioms actual_136_B_lower_76_to82_unfitted
end FranklV22YZLateAllowance136Lower76To82Singletons
