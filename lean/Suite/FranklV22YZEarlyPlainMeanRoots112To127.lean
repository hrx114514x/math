import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyPlainMeanAxis

namespace FranklV22YZEarlyPlainMeanRoots112To127
open Real Set FranklV22YZIntervals FranklV22YZEarlyLowerRectangleCover
open FranklV22YZEarlyLowerNumericCell FranklV22YZEarlyPlainMeanAxis

def axisPass := plainMeanAxisPass

theorem axis_pass_sound {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q) (H : axisPass Q M=true) :
    0.6112≤m → q≤0.8524 → ExactCell q m := by
  intro m0 q1
  exact plainMeanAxisPass_sound HQ HM ⟨by linarith,by linarith⟩ H


def Q112To113 : QInterval := ⟨0.82225,0.82601875⟩
def M112To113 : QInterval := ⟨0.6112,0.82601875⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots112To113_axis_boolean : start axisPass 18 1 Q112To113 M112To113=true := by native_decide

theorem original_roots112To113_actual_lower {q m : ℝ}
    (hq : Holds Q112To113 q) (hm : Holds M112To113 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots112To113_axis_boolean) M R

#print axioms original_roots112To113_actual_lower

def Q114To115 : QInterval := ⟨0.82601875,0.8297875⟩
def M114To115 : QInterval := ⟨0.6112,0.8297875⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots114To115_axis_boolean : start axisPass 18 1 Q114To115 M114To115=true := by native_decide

theorem original_roots114To115_actual_lower {q m : ℝ}
    (hq : Holds Q114To115 q) (hm : Holds M114To115 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots114To115_axis_boolean) M R

#print axioms original_roots114To115_actual_lower

def Q116To117 : QInterval := ⟨0.8297875,0.83355625⟩
def M116To117 : QInterval := ⟨0.6112,0.83355625⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots116To117_axis_boolean : start axisPass 18 1 Q116To117 M116To117=true := by native_decide

theorem original_roots116To117_actual_lower {q m : ℝ}
    (hq : Holds Q116To117 q) (hm : Holds M116To117 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots116To117_axis_boolean) M R

#print axioms original_roots116To117_actual_lower

def Q118To119 : QInterval := ⟨0.83355625,0.837325⟩
def M118To119 : QInterval := ⟨0.6112,0.837325⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots118To119_axis_boolean : start axisPass 18 1 Q118To119 M118To119=true := by native_decide

theorem original_roots118To119_actual_lower {q m : ℝ}
    (hq : Holds Q118To119 q) (hm : Holds M118To119 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots118To119_axis_boolean) M R

#print axioms original_roots118To119_actual_lower

def Q120To121 : QInterval := ⟨0.837325,0.84109375⟩
def M120To121 : QInterval := ⟨0.6112,0.84109375⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots120To121_axis_boolean : start axisPass 18 1 Q120To121 M120To121=true := by native_decide

theorem original_roots120To121_actual_lower {q m : ℝ}
    (hq : Holds Q120To121 q) (hm : Holds M120To121 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots120To121_axis_boolean) M R

#print axioms original_roots120To121_actual_lower

def Q122To123 : QInterval := ⟨0.84109375,0.8448625⟩
def M122To123 : QInterval := ⟨0.6112,0.8448625⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots122To123_axis_boolean : start axisPass 18 1 Q122To123 M122To123=true := by native_decide

theorem original_roots122To123_actual_lower {q m : ℝ}
    (hq : Holds Q122To123 q) (hm : Holds M122To123 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots122To123_axis_boolean) M R

#print axioms original_roots122To123_actual_lower

def Q124To125 : QInterval := ⟨0.8448625,0.84863125⟩
def M124To125 : QInterval := ⟨0.6112,0.84863125⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots124To125_axis_boolean : start axisPass 18 1 Q124To125 M124To125=true := by native_decide

theorem original_roots124To125_actual_lower {q m : ℝ}
    (hq : Holds Q124To125 q) (hm : Holds M124To125 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots124To125_axis_boolean) M R

#print axioms original_roots124To125_actual_lower

def Q126To127 : QInterval := ⟨0.84863125,0.8524⟩
def M126To127 : QInterval := ⟨0.6112,0.8524⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 10000 in
theorem roots126To127_axis_boolean : start axisPass 18 1 Q126To127 M126To127=true := by native_decide

theorem original_roots126To127_actual_lower {q m : ℝ}
    (hq : Holds Q126To127 q) (hm : Holds M126To127 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots126To127_axis_boolean) M R

#print axioms original_roots126To127_actual_lower

end FranklV22YZEarlyPlainMeanRoots112To127

