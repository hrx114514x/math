import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisMidLowRoots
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


def Q12To15 : QInterval := ⟨0.6338125,0.64135⟩
def M12To15 : QInterval := ⟨0.6112,0.64135⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots12To15_axis_boolean : start axisPass 16 1 Q12To15 M12To15=true := by native_decide

theorem original_roots12To15_actual_lower {q m : ℝ}
    (hq : Holds Q12To15 q) (hm : Holds M12To15 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 1 hq hm O roots12To15_axis_boolean) M R

#print axioms original_roots12To15_actual_lower

def Q16To19 : QInterval := ⟨0.64135,0.6488875⟩
def M16To19 : QInterval := ⟨0.6112,0.6488875⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots16To19_axis_boolean : start axisPass 16 1 Q16To19 M16To19=true := by native_decide

theorem original_roots16To19_actual_lower {q m : ℝ}
    (hq : Holds Q16To19 q) (hm : Holds M16To19 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 1 hq hm O roots16To19_axis_boolean) M R

#print axioms original_roots16To19_actual_lower
end FranklV22YZEarlyOneAxisMidLowRoots
