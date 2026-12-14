import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisRoots64To79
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


def Q64To65 : QInterval := ⟨0.7318,0.73556875⟩
def M64To65 : QInterval := ⟨0.6112,0.73556875⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots64To65_axis_boolean : start axisPass 18 1 Q64To65 M64To65=true := by native_decide

theorem original_roots64To65_actual_lower {q m : ℝ}
    (hq : Holds Q64To65 q) (hm : Holds M64To65 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots64To65_axis_boolean) M R

#print axioms original_roots64To65_actual_lower


def Q66To67 : QInterval := ⟨0.73556875,0.7393375⟩
def M66To67 : QInterval := ⟨0.6112,0.7393375⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots66To67_axis_boolean : start axisPass 18 1 Q66To67 M66To67=true := by native_decide

theorem original_roots66To67_actual_lower {q m : ℝ}
    (hq : Holds Q66To67 q) (hm : Holds M66To67 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots66To67_axis_boolean) M R

#print axioms original_roots66To67_actual_lower


def Q68To69 : QInterval := ⟨0.7393375,0.74310625⟩
def M68To69 : QInterval := ⟨0.6112,0.74310625⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots68To69_axis_boolean : start axisPass 18 1 Q68To69 M68To69=true := by native_decide

theorem original_roots68To69_actual_lower {q m : ℝ}
    (hq : Holds Q68To69 q) (hm : Holds M68To69 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots68To69_axis_boolean) M R

#print axioms original_roots68To69_actual_lower


def Q70To71 : QInterval := ⟨0.74310625,0.746875⟩
def M70To71 : QInterval := ⟨0.6112,0.746875⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots70To71_axis_boolean : start axisPass 18 1 Q70To71 M70To71=true := by native_decide

theorem original_roots70To71_actual_lower {q m : ℝ}
    (hq : Holds Q70To71 q) (hm : Holds M70To71 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots70To71_axis_boolean) M R

#print axioms original_roots70To71_actual_lower


def Q72To73 : QInterval := ⟨0.746875,0.75064375⟩
def M72To73 : QInterval := ⟨0.6112,0.75064375⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots72To73_axis_boolean : start axisPass 18 1 Q72To73 M72To73=true := by native_decide

theorem original_roots72To73_actual_lower {q m : ℝ}
    (hq : Holds Q72To73 q) (hm : Holds M72To73 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots72To73_axis_boolean) M R

#print axioms original_roots72To73_actual_lower


def Q74To75 : QInterval := ⟨0.75064375,0.7544125⟩
def M74To75 : QInterval := ⟨0.6112,0.7544125⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots74To75_axis_boolean : start axisPass 18 1 Q74To75 M74To75=true := by native_decide

theorem original_roots74To75_actual_lower {q m : ℝ}
    (hq : Holds Q74To75 q) (hm : Holds M74To75 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots74To75_axis_boolean) M R

#print axioms original_roots74To75_actual_lower


def Q76To77 : QInterval := ⟨0.7544125,0.75818125⟩
def M76To77 : QInterval := ⟨0.6112,0.75818125⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots76To77_axis_boolean : start axisPass 18 1 Q76To77 M76To77=true := by native_decide

theorem original_roots76To77_actual_lower {q m : ℝ}
    (hq : Holds Q76To77 q) (hm : Holds M76To77 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots76To77_axis_boolean) M R

#print axioms original_roots76To77_actual_lower


def Q78To79 : QInterval := ⟨0.75818125,0.76195⟩
def M78To79 : QInterval := ⟨0.6112,0.76195⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots78To79_axis_boolean : start axisPass 18 1 Q78To79 M78To79=true := by native_decide

theorem original_roots78To79_actual_lower {q m : ℝ}
    (hq : Holds Q78To79 q) (hm : Holds M78To79 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots78To79_axis_boolean) M R

#print axioms original_roots78To79_actual_lower


end FranklV22YZEarlyOneAxisRoots64To79
