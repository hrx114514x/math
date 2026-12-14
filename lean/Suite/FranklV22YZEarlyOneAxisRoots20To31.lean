import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisRoots20To31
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


def Q20To23 : QInterval := ⟨0.6488875,0.656425⟩
def M20To23 : QInterval := ⟨0.6112,0.656425⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots20To23_axis_boolean : start axisPass 16 1 Q20To23 M20To23=true := by native_decide

theorem original_roots20To23_actual_lower {q m : ℝ}
    (hq : Holds Q20To23 q) (hm : Holds M20To23 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 1 hq hm O roots20To23_axis_boolean) M R

#print axioms original_roots20To23_actual_lower

def Q24To31 : QInterval := ⟨0.656425,0.67150⟩
def M24To31 : QInterval := ⟨0.6112,0.67150⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots24To31_axis_boolean : start axisPass 16 2 Q24To31 M24To31=true := by native_decide

theorem original_roots24To31_actual_lower {q m : ℝ}
    (hq : Holds Q24To31 q) (hm : Holds M24To31 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 2 hq hm O roots24To31_axis_boolean) M R

#print axioms original_roots24To31_actual_lower
end FranklV22YZEarlyOneAxisRoots20To31
