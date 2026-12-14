import Suite.FranklV22YZEarlyLowerContinuousFirst80
import Suite.FranklV22YZEarlyOneAxisRoots80To95
import Suite.FranklV22YZEarlyHybridShapeRoots96To111
import Suite.FranklV22YZEarlyPlainMeanRoots112To127

namespace FranklV22YZEarlyLowerContinuousAll128
open FranklV22YZIntervals FranklV22YZEarlyLowerNumericCell
open FranklV22YZEarlyLowerContinuousFirst80
open FranklV22YZEarlyOneAxisRoots80To95
open FranklV22YZEarlyHybridShapeRoots96To111
open FranklV22YZEarlyPlainMeanRoots112To127
set_option maxHeartbeats 7000000

/-- Original full continuous low-early certificate. Its subproofs cover
the full triangle, not just endpoints or m=q. -/
theorem original_full_early_lower_continuous {q m : ℝ}
    (M : 0.6112≤m) (O : m≤q) (roof : q≤0.8524) : ExactCell q m := by
  by_cases init : q≤0.76195
  · exact original_first80_early_lower_continuous M O init
  by_cases mid : q≤0.7921
  · exact original_roots80To95_early_lower_continuous (le_of_lt (lt_of_not_ge init)) M O mid
  by_cases cut96 : q≤0.795868750
  · exact original_roots96To97_actual_lower
      (by norm_num [Holds,Q96To97,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M96To97,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut98 : q≤0.799637500
  · exact original_roots98To99_actual_lower
      (by norm_num [Holds,Q98To99,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M98To99,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut100 : q≤0.803406250
  · exact original_roots100To101_actual_lower
      (by norm_num [Holds,Q100To101,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M100To101,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut102 : q≤0.807175000
  · exact original_roots102To103_actual_lower
      (by norm_num [Holds,Q102To103,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M102To103,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut104 : q≤0.810943750
  · exact original_roots104To105_actual_lower
      (by norm_num [Holds,Q104To105,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M104To105,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut106 : q≤0.814712500
  · exact original_roots106To107_actual_lower
      (by norm_num [Holds,Q106To107,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M106To107,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut108 : q≤0.818481250
  · exact original_roots108To109_actual_lower
      (by norm_num [Holds,Q108To109,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M108To109,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut110 : q≤0.822250000
  · exact original_roots110To111_actual_lower
      (by norm_num [Holds,Q110To111,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M110To111,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut112 : q≤0.826018750
  · exact original_roots112To113_actual_lower
      (by norm_num [Holds,Q112To113,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M112To113,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut114 : q≤0.829787500
  · exact original_roots114To115_actual_lower
      (by norm_num [Holds,Q114To115,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M114To115,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut116 : q≤0.833556250
  · exact original_roots116To117_actual_lower
      (by norm_num [Holds,Q116To117,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M116To117,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut118 : q≤0.837325000
  · exact original_roots118To119_actual_lower
      (by norm_num [Holds,Q118To119,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M118To119,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut120 : q≤0.841093750
  · exact original_roots120To121_actual_lower
      (by norm_num [Holds,Q120To121,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M120To121,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut122 : q≤0.844862500
  · exact original_roots122To123_actual_lower
      (by norm_num [Holds,Q122To123,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M122To123,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases cut124 : q≤0.848631250
  · exact original_roots124To125_actual_lower
      (by norm_num [Holds,Q124To125,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M124To125,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  exact original_roots126To127_actual_lower
    (by norm_num [Holds,Q126To127,Rat.cast_ofScientific]; constructor <;> linarith)
    (by norm_num [Holds,M126To127,Rat.cast_ofScientific]; constructor <;> linarith)
    M O roof

end FranklV22YZEarlyLowerContinuousAll128
#print axioms FranklV22YZEarlyLowerContinuousAll128.original_full_early_lower_continuous
