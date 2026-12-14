import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisRoot05
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyLowerRectangleCover
open FranklV22YZEarlyLowerNumericCell
open FranklV22YZEarlyLowerOneAxisCenter

def axisPass := cellPass monotoneCenter

theorem axis_pass_sound {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q) (H : axisPass Q M=true) :
    0.6112≤m → q≤0.8524 → ExactCell q m := by
  intro m0 q1
  exact exactCell_of_checked monotoneCenter_sound HQ HM m0 hmq ⟨by linarith,by linarith⟩ H

def Q05 : QInterval := ⟨0.620621875,0.62250625⟩
def M05 : QInterval := ⟨0.6112,0.62250625⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem root05_axis_boolean : explore axisPass 16 Q05 M05=true := by native_decide

theorem original_root05_actual_lower {q m : ℝ}
    (hq : Holds Q05 q) (hm : Holds M05 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (explore_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 hq hm O root05_axis_boolean) M R

end FranklV22YZEarlyOneAxisRoot05
#print axioms FranklV22YZEarlyOneAxisRoot05.original_root05_actual_lower
