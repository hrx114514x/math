import Suite.FranklV22YZEarlyOneAxisRoots00_03
import Suite.FranklV22YZEarlyOneAxisNextRoots
import Suite.FranklV22YZEarlyOneAxisRoot05
import Suite.FranklV22YZEarlyLowerRoot06
import Suite.FranklV22YZEarlyOneAxisRoots12To19
import Suite.FranklV22YZEarlyOneAxisRoots20To31

namespace FranklV22YZEarlyLowerContinuousFirst32
open FranklV22YZIntervals FranklV22YZEarlyLowerNumericCell FranklV22YZEarlyLowerCoverage
open FranklV22YZEarlyOneAxisRoots00To03 FranklV22YZEarlyOneAxisNextRoots
open FranklV22YZEarlyOneAxisRoot05 FranklV22YZEarlyLowerRoot06
open FranklV22YZEarlyOneAxisMidLowRoots FranklV22YZEarlyOneAxisRoots20To31
set_option maxHeartbeats 2800000

/-- The exact original true early lower score on the contiguous first
32 original closed q rectangles with all admissible m, not a representative
point or sampled spot check. Reuses already proved certificates. -/
theorem original_first32_early_lower_continuous {q m : ℝ}
    (M : 0.6112≤m) (O : m≤q) (R : q≤0.67150) :
    ExactCell q m := by
  have roof : q≤0.8524 := by linarith
  by_cases b0 : q≤0.6187375
  · exact original_roots00_03_actual_lower
      (by norm_num [Holds,Q00To03,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,Q00To03,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b1 : q≤0.620621875
  · exact original_roots04_actual_lower
      (by norm_num [Holds,Q04,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M04,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b2 : q≤0.62250625
  · exact original_root05_actual_lower
      (by norm_num [Holds,Q05,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M05,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b3 : q≤0.624390625
  · refine explore_checked_to_real 26 (Q:=⟨0.62250625,0.624390625⟩)
      (M:=⟨0.6112,0.624390625⟩) ?_ ?_ M O roof literal_root06_checked <;>
      norm_num [Holds,Rat.cast_ofScientific] <;> constructor <;> linarith
  by_cases b4 : q≤0.626275
  · exact original_roots07_actual_lower
      (by norm_num [Holds,Q07,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M07,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b5 : q≤0.6338125
  · exact original_roots08To11_actual_lower
      (by norm_num [Holds,Q08To11,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M08To11,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b6 : q≤0.64135
  · exact original_roots12To15_actual_lower
      (by norm_num [Holds,Q12To15,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M12To15,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b7 : q≤0.6488875
  · exact original_roots16To19_actual_lower
      (by norm_num [Holds,Q16To19,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M16To19,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases b8 : q≤0.656425
  · exact original_roots20To23_actual_lower
      (by norm_num [Holds,Q20To23,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M20To23,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  exact original_roots24To31_actual_lower
    (by norm_num [Holds,Q24To31,Rat.cast_ofScientific]; constructor <;> linarith)
    (by norm_num [Holds,M24To31,Rat.cast_ofScientific]; constructor <;> linarith)
    M O roof

end FranklV22YZEarlyLowerContinuousFirst32

#print axioms FranklV22YZEarlyLowerContinuousFirst32.original_first32_early_lower_continuous

