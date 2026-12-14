import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyLowerOneAxisCenter

namespace FranklV22YZEarlyOneAxisRoots80To95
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


def Q80To81 : QInterval := ⟨0.76195,0.76571875⟩
def M80To81 : QInterval := ⟨0.6112,0.76571875⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots80To81_axis_boolean : start axisPass 18 1 Q80To81 M80To81=true := by native_decide

theorem original_roots80To81_actual_lower {q m : ℝ}
    (hq : Holds Q80To81 q) (hm : Holds M80To81 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots80To81_axis_boolean) M R

#print axioms original_roots80To81_actual_lower


def Q82To83 : QInterval := ⟨0.76571875,0.7694875⟩
def M82To83 : QInterval := ⟨0.6112,0.7694875⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots82To83_axis_boolean : start axisPass 18 1 Q82To83 M82To83=true := by native_decide

theorem original_roots82To83_actual_lower {q m : ℝ}
    (hq : Holds Q82To83 q) (hm : Holds M82To83 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots82To83_axis_boolean) M R

#print axioms original_roots82To83_actual_lower


def Q84To85 : QInterval := ⟨0.7694875,0.77325625⟩
def M84To85 : QInterval := ⟨0.6112,0.77325625⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots84To85_axis_boolean : start axisPass 18 1 Q84To85 M84To85=true := by native_decide

theorem original_roots84To85_actual_lower {q m : ℝ}
    (hq : Holds Q84To85 q) (hm : Holds M84To85 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots84To85_axis_boolean) M R

#print axioms original_roots84To85_actual_lower


def Q86To87 : QInterval := ⟨0.77325625,0.777025⟩
def M86To87 : QInterval := ⟨0.6112,0.777025⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots86To87_axis_boolean : start axisPass 18 1 Q86To87 M86To87=true := by native_decide

theorem original_roots86To87_actual_lower {q m : ℝ}
    (hq : Holds Q86To87 q) (hm : Holds M86To87 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots86To87_axis_boolean) M R

#print axioms original_roots86To87_actual_lower


def Q88To89 : QInterval := ⟨0.777025,0.78079375⟩
def M88To89 : QInterval := ⟨0.6112,0.78079375⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots88To89_axis_boolean : start axisPass 18 1 Q88To89 M88To89=true := by native_decide

theorem original_roots88To89_actual_lower {q m : ℝ}
    (hq : Holds Q88To89 q) (hm : Holds M88To89 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots88To89_axis_boolean) M R

#print axioms original_roots88To89_actual_lower


def Q90To91 : QInterval := ⟨0.78079375,0.7845625⟩
def M90To91 : QInterval := ⟨0.6112,0.7845625⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots90To91_axis_boolean : start axisPass 18 1 Q90To91 M90To91=true := by native_decide

theorem original_roots90To91_actual_lower {q m : ℝ}
    (hq : Holds Q90To91 q) (hm : Holds M90To91 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots90To91_axis_boolean) M R

#print axioms original_roots90To91_actual_lower


def Q92To93 : QInterval := ⟨0.7845625,0.78833125⟩
def M92To93 : QInterval := ⟨0.6112,0.78833125⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots92To93_axis_boolean : start axisPass 18 1 Q92To93 M92To93=true := by native_decide

theorem original_roots92To93_actual_lower {q m : ℝ}
    (hq : Holds Q92To93 q) (hm : Holds M92To93 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots92To93_axis_boolean) M R

#print axioms original_roots92To93_actual_lower


def Q94To95 : QInterval := ⟨0.78833125,0.7921⟩
def M94To95 : QInterval := ⟨0.6112,0.7921⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem roots94To95_axis_boolean : start axisPass 18 1 Q94To95 M94To95=true := by native_decide

theorem original_roots94To95_actual_lower {q m : ℝ}
    (hq : Holds Q94To95 q) (hm : Holds M94To95 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m :=
  (start_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 18 1 hq hm O roots94To95_axis_boolean) M R

#print axioms original_roots94To95_actual_lower


/-- Continuous exact source positivity on original closed roots 80 through 95.
The mean ranges over the whole original admissible interval. -/
theorem original_roots80To95_early_lower_continuous {q m : ℝ}
    (L : 0.76195≤q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.7921) :
    ExactCell q m := by
  have roof : q≤0.8524 := by linarith
  by_cases h0 : q≤0.76571875
  · exact original_roots80To81_actual_lower
      (by norm_num [Holds,Q80To81,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M80To81,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases h1 : q≤0.7694875
  · exact original_roots82To83_actual_lower
      (by norm_num [Holds,Q82To83,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M82To83,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases h2 : q≤0.77325625
  · exact original_roots84To85_actual_lower
      (by norm_num [Holds,Q84To85,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M84To85,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases h3 : q≤0.777025
  · exact original_roots86To87_actual_lower
      (by norm_num [Holds,Q86To87,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M86To87,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases h4 : q≤0.78079375
  · exact original_roots88To89_actual_lower
      (by norm_num [Holds,Q88To89,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M88To89,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases h5 : q≤0.7845625
  · exact original_roots90To91_actual_lower
      (by norm_num [Holds,Q90To91,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M90To91,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  by_cases h6 : q≤0.78833125
  · exact original_roots92To93_actual_lower
      (by norm_num [Holds,Q92To93,Rat.cast_ofScientific]; constructor <;> linarith)
      (by norm_num [Holds,M92To93,Rat.cast_ofScientific]; constructor <;> linarith)
      M O roof
  exact original_roots94To95_actual_lower
    (by norm_num [Holds,Q94To95,Rat.cast_ofScientific]; constructor <;> linarith)
    (by norm_num [Holds,M94To95,Rat.cast_ofScientific]; constructor <;> linarith)
    M O roof
#print axioms original_roots80To95_early_lower_continuous

end FranklV22YZEarlyOneAxisRoots80To95
