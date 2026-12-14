import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisNextRoots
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


def Q04 : QInterval := ⟨0.6187375,0.620621875⟩
def M04 : QInterval := ⟨0.6112,0.620621875⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots04_axis_boolean : start axisPass 16 0 Q04 M04=true := by native_decide

theorem original_roots04_actual_lower {q m : ℝ}
    (hq : Holds Q04 q) (hm : Holds M04 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 0 hq hm O roots04_axis_boolean) M R

#print axioms original_roots04_actual_lower

def Q07 : QInterval := ⟨0.624390625,0.626275⟩
def M07 : QInterval := ⟨0.6112,0.626275⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots07_axis_boolean : start axisPass 16 0 Q07 M07=true := by native_decide

theorem original_roots07_actual_lower {q m : ℝ}
    (hq : Holds Q07 q) (hm : Holds M07 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 0 hq hm O roots07_axis_boolean) M R

#print axioms original_roots07_actual_lower

def Q08To11 : QInterval := ⟨0.626275,0.6338125⟩
def M08To11 : QInterval := ⟨0.6112,0.6338125⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots08To11_axis_boolean : start axisPass 16 2 Q08To11 M08To11=true := by native_decide

theorem original_roots08To11_actual_lower {q m : ℝ}
    (hq : Holds Q08To11 q) (hm : Holds M08To11 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 16 2 hq hm O roots08To11_axis_boolean) M R

#print axioms original_roots08To11_actual_lower
end FranklV22YZEarlyOneAxisNextRoots
