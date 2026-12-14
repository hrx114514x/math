import Suite.FranklV22YZEarlyLowerContinuousFirst32
import Suite.FranklV22YZEarlyOneAxisRoots32To63
import Suite.FranklV22YZEarlyOneAxisRoots64To79

namespace FranklV22YZEarlyLowerContinuousFirst80
open FranklV22YZIntervals FranklV22YZEarlyLowerNumericCell
open FranklV22YZEarlyLowerContinuousFirst32 FranklV22YZEarlyOneAxisRoots32To63
open FranklV22YZEarlyOneAxisRoots64To79
set_option maxHeartbeats 3200000

/-- Actual original early lower on the entire contiguous first 80 source
q ranges and all means in the true triangular domain. -/
theorem original_first80_early_lower_continuous {q m : ℝ}
    (M : 0.6112≤m) (O : m≤q) (R : q≤0.76195) : ExactCell q m := by
  have roof : q≤0.8524 := by linarith
  by_cases init : q≤0.67150
  · exact original_first32_early_lower_continuous M O init
  by_cases b0 : q≤0.70165
  · exact original_roots32To47_actual_lower
      (by norm_num [Holds,Q32To47,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M32To47,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b1 : q≤0.73180
  · exact original_roots48To63_actual_lower
      (by norm_num [Holds,Q48To63,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M48To63,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b2 : q≤0.73556875
  · exact original_roots64To65_actual_lower
      (by norm_num [Holds,Q64To65,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M64To65,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b3 : q≤0.7393375
  · exact original_roots66To67_actual_lower
      (by norm_num [Holds,Q66To67,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M66To67,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b4 : q≤0.74310625
  · exact original_roots68To69_actual_lower
      (by norm_num [Holds,Q68To69,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M68To69,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b5 : q≤0.746875
  · exact original_roots70To71_actual_lower
      (by norm_num [Holds,Q70To71,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M70To71,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b6 : q≤0.75064375
  · exact original_roots72To73_actual_lower
      (by norm_num [Holds,Q72To73,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M72To73,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b7 : q≤0.7544125
  · exact original_roots74To75_actual_lower
      (by norm_num [Holds,Q74To75,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M74To75,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b8 : q≤0.75818125
  · exact original_roots76To77_actual_lower
      (by norm_num [Holds,Q76To77,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M76To77,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  exact original_roots78To79_actual_lower
    (by norm_num [Holds,Q78To79,Rat.cast_ofScientific]; constructor <;> linarith)
    (by norm_num [Holds,M78To79,Rat.cast_ofScientific]; constructor <;> linarith)
    M O roof

end FranklV22YZEarlyLowerContinuousFirst80

#print axioms FranklV22YZEarlyLowerContinuousFirst80.original_first80_early_lower_continuous

