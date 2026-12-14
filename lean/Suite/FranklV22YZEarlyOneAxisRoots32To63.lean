import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisRoots32To63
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


def Q32To47 : QInterval := ⟨0.67150,0.70165⟩
def M32To47 : QInterval := ⟨0.6112,0.70165⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots32To47_axis_boolean : start axisPass 16 2 Q32To47 M32To47=true := by native_decide

theorem original_roots32To47_actual_lower {q m : ℝ}
    (hq : Holds Q32To47 q) (hm : Holds M32To47 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 2 hq hm O roots32To47_axis_boolean) M R

#print axioms original_roots32To47_actual_lower

def Q48To63 : QInterval := ⟨0.70165,0.73180⟩
def M48To63 : QInterval := ⟨0.6112,0.73180⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots48To63_axis_boolean : start axisPass 16 2 Q48To63 M48To63=true := by native_decide

theorem original_roots48To63_actual_lower {q m : ℝ}
    (hq : Holds Q48To63 q) (hm : Holds M48To63 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 2 hq hm O roots48To63_axis_boolean) M R

#print axioms original_roots48To63_actual_lower
end FranklV22YZEarlyOneAxisRoots32To63
