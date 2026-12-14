import Suite.FranklV22YZEarlyLowerCoverage
import Suite.FranklV22YZEarlyPlainMeanAxis

namespace FranklV22YZEarlyHybridShapeRoots96To111
open Real Set FranklV22YZIntervals FranklV22YZEarlyLowerRectangleCover
open FranklV22YZEarlyLowerNumericCell FranklV22YZEarlyLowerOneAxisCenter FranklV22YZEarlyPlainMeanAxis
open FranklV22YZEarlyDirectedFull (mid left right box_cases)

def axisPass (Q M : QInterval) : Bool := plainMeanAxisPass Q M || cellPass monotoneCenter Q M

theorem axis_pass_sound {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q) (H : axisPass Q M=true) :
    0.6112≤m → q≤0.8524 → ExactCell q m := by
  intro m0 q1
  rcases Bool.or_eq_true_iff.mp H with HH|HH
  · exact plainMeanAxisPass_sound HQ HM ⟨by linarith,by linarith⟩ HH
  · exact exactCell_of_checked monotoneCenter_sound HQ HM m0 hmq ⟨by linarith,by linarith⟩ HH

inductive TileShape where
  | leaf
  | splitQ (l r : TileShape)
  | splitM (l r : TileShape)

def parseShape : List Char → Option (List TileShape)
  | [] => some []
  | c::cs =>
    match c, parseShape cs with
    | '0', some rest => some (.leaf::rest)
    | '1', some (l::r::rest) => some (.splitQ l r::rest)
    | '2', some (l::r::rest) => some (.splitM l r::rest)
    | _, _ => none

def checkShape (pass : QInterval→QInterval→Bool) (fuel : ℕ) :
    TileShape→QInterval→QInterval→Bool
  | .leaf,Q,M => explore pass fuel Q M
  | .splitQ l r,Q,M =>
    let T := trim Q M
    if T.hi<T.lo then true else
      checkShape pass fuel l (left Q) T && checkShape pass fuel r (right Q) T
  | .splitM l r,Q,M =>
    let T := trim Q M
    if T.hi<T.lo then true else
      checkShape pass fuel l Q (left T) && checkShape pass fuel r Q (right T)

def checkText (pass : QInterval→QInterval→Bool) (fuel : ℕ) (src : String) (Q M : QInterval) : Bool :=
  match parseShape src.toList with
  | some [shape] => checkShape pass fuel shape Q M
  | _ => false

theorem checkShape_sound (pass : QInterval→QInterval→Bool) (P : ℝ→ℝ→Prop)
    (cert : ∀ {Q M q m}, Holds Q q → Holds M m → m≤q → pass Q M=true → P q m)
    (fuel : ℕ) (shape : TileShape) {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q) (H : checkShape pass fuel shape Q M=true) :
    P q m := by
  induction shape generalizing Q M with
  | leaf => exact explore_sound pass P cert fuel HQ HM hmq H
  | splitQ l r ihl ihr =>
    have K := trim_ok HQ HM hmq
    have NE : ¬(trim Q M).hi<(trim Q M).lo :=
      fun h => not_lt_of_ge (K.1.trans K.2) (Rat.cast_lt.mpr h)
    have J := Bool.and_eq_true_iff.mp (by simpa only [checkShape,if_neg NE] using H :
      (checkShape pass fuel l (left Q) (trim Q M) && checkShape pass fuel r (right Q) (trim Q M))=true)
    rcases box_cases HQ with L|R
    · exact ihl L K J.1
    · exact ihr R K J.2
  | splitM l r ihl ihr =>
    have K := trim_ok HQ HM hmq
    have NE : ¬(trim Q M).hi<(trim Q M).lo :=
      fun h => not_lt_of_ge (K.1.trans K.2) (Rat.cast_lt.mpr h)
    have J := Bool.and_eq_true_iff.mp (by simpa only [checkShape,if_neg NE] using H :
      (checkShape pass fuel l Q (left (trim Q M)) && checkShape pass fuel r Q (right (trim Q M)))=true)
    rcases box_cases K with L|R
    · exact ihl HQ L J.1
    · exact ihr HQ R J.2

theorem checkText_sound (pass : QInterval→QInterval→Bool) (P : ℝ→ℝ→Prop)
    (cert : ∀ {Q M q m}, Holds Q q → Holds M m → m≤q → pass Q M=true → P q m)
    (fuel : ℕ) (src : String) {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hmq : m≤q) (H : checkText pass fuel src Q M=true) :
    P q m := by
  unfold checkText at H
  split at H
  next => exact checkShape_sound pass P cert fuel _ HQ HM hmq H
  next => contradiction

def tileQ (i : ℕ) : QInterval :=
  ⟨0.6112+(i:ℚ)*0.001884375,0.6112+((i+1:ℕ):ℚ)*0.001884375⟩

def tileM (i : ℕ) : QInterval := ⟨0.6112,(tileQ i).hi⟩

theorem tileM_of_bounds {i : ℕ} {q m : ℝ} (hq : Holds (tileQ i) q) (hm : 0.6112≤m)
    (O : m≤q) : Holds (tileM i) m := by
  refine ⟨?_,O.trans hq.2⟩
  norm_num [tileM] at hm ⊢
  exact hm

set_option maxHeartbeats 5500000
set_option maxRecDepth 10000

private theorem shape96 : checkText axisPass 8 "222222212121200200021200200002121210002100002121000210000000000200200" (tileQ 96) (tileM 96)=true := by native_decide

theorem original_root96_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 96) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape96) M R

private theorem shape97 : checkText axisPass 8 "222222212121000002100000000200200" (tileQ 97) (tileM 97)=true := by native_decide

theorem original_root97_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 97) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape97) M R

private theorem shape98 : checkText axisPass 8 "22222221000000200200200" (tileQ 98) (tileM 98)=true := by native_decide

theorem original_root98_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 98) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape98) M R

private theorem shape99 : checkText axisPass 8 "22222221000000200200200" (tileQ 99) (tileM 99)=true := by native_decide

theorem original_root99_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 99) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape99) M R

private theorem shape100 : checkText axisPass 8 "22222000200200200" (tileQ 100) (tileM 100)=true := by native_decide

theorem original_root100_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 100) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape100) M R

private theorem shape101 : checkText axisPass 8 "22222000200200200" (tileQ 101) (tileM 101)=true := by native_decide

theorem original_root101_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 101) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape101) M R

private theorem shape102 : checkText axisPass 8 "22222000200200200" (tileQ 102) (tileM 102)=true := by native_decide

theorem original_root102_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 102) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape102) M R

private theorem shape103 : checkText axisPass 8 "22222000200200200" (tileQ 103) (tileM 103)=true := by native_decide

theorem original_root103_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 103) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape103) M R

private theorem shape104 : checkText axisPass 8 "2222200200200200200" (tileQ 104) (tileM 104)=true := by native_decide

theorem original_root104_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 104) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape104) M R

private theorem shape105 : checkText axisPass 8 "222222000200200200200" (tileQ 105) (tileM 105)=true := by native_decide

theorem original_root105_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 105) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape105) M R

private theorem shape106 : checkText axisPass 8 "222222000200200200200" (tileQ 106) (tileM 106)=true := by native_decide

theorem original_root106_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 106) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape106) M R

private theorem shape107 : checkText axisPass 8 "22222200200200200200200" (tileQ 107) (tileM 107)=true := by native_decide

theorem original_root107_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 107) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape107) M R

private theorem shape108 : checkText axisPass 8 "2222222000200200200200200" (tileQ 108) (tileM 108)=true := by native_decide

theorem original_root108_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 108) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape108) M R

private theorem shape109 : checkText axisPass 8 "22222221001002002200022000200200200" (tileQ 109) (tileM 109)=true := by native_decide

theorem original_root109_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 109) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape109) M R

private theorem shape110 : checkText axisPass 8 "222222210010021001002200022000200200200" (tileQ 110) (tileM 110)=true := by native_decide

theorem original_root110_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 110) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape110) M R

private theorem shape111 : checkText axisPass 8 "2222222100100210010022100020022000200200200" (tileQ 111) (tileM 111)=true := by native_decide

theorem original_root111_actual_lower {q m : ℝ}
    (hq : Holds (tileQ 111) q) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) : ExactCell q m :=
  (checkText_sound axisPass (fun q m=>0.6112≤m→q≤0.8524→ExactCell q m)
    axis_pass_sound 8 _ hq (tileM_of_bounds hq M O) O shape111) M R

def Q96To97 : QInterval := ⟨0.7921,0.79586875⟩
def M96To97 : QInterval := ⟨0.6112,0.79586875⟩
private theorem left96To97 : left Q96To97=tileQ 96 := by
  unfold left mid Q96To97 tileQ
  congr 1 <;> norm_num
private theorem right96To97 : right Q96To97=tileQ 97 := by
  unfold right mid Q96To97 tileQ
  congr 1 <;> norm_num

theorem original_roots96To97_actual_lower {q m : ℝ}
    (hq : Holds Q96To97 q) (hm : Holds M96To97 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left96To97] at hql
    exact original_root96_actual_lower hql M O R
  · rw [right96To97] at hqr
    exact original_root97_actual_lower hqr M O R

#print axioms original_roots96To97_actual_lower

def Q98To99 : QInterval := ⟨0.79586875,0.7996375⟩
def M98To99 : QInterval := ⟨0.6112,0.7996375⟩
private theorem left98To99 : left Q98To99=tileQ 98 := by
  unfold left mid Q98To99 tileQ
  congr 1 <;> norm_num
private theorem right98To99 : right Q98To99=tileQ 99 := by
  unfold right mid Q98To99 tileQ
  congr 1 <;> norm_num

theorem original_roots98To99_actual_lower {q m : ℝ}
    (hq : Holds Q98To99 q) (hm : Holds M98To99 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left98To99] at hql
    exact original_root98_actual_lower hql M O R
  · rw [right98To99] at hqr
    exact original_root99_actual_lower hqr M O R

#print axioms original_roots98To99_actual_lower

def Q100To101 : QInterval := ⟨0.7996375,0.80340625⟩
def M100To101 : QInterval := ⟨0.6112,0.80340625⟩
private theorem left100To101 : left Q100To101=tileQ 100 := by
  unfold left mid Q100To101 tileQ
  congr 1 <;> norm_num
private theorem right100To101 : right Q100To101=tileQ 101 := by
  unfold right mid Q100To101 tileQ
  congr 1 <;> norm_num

theorem original_roots100To101_actual_lower {q m : ℝ}
    (hq : Holds Q100To101 q) (hm : Holds M100To101 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left100To101] at hql
    exact original_root100_actual_lower hql M O R
  · rw [right100To101] at hqr
    exact original_root101_actual_lower hqr M O R

#print axioms original_roots100To101_actual_lower

def Q102To103 : QInterval := ⟨0.80340625,0.807175⟩
def M102To103 : QInterval := ⟨0.6112,0.807175⟩
private theorem left102To103 : left Q102To103=tileQ 102 := by
  unfold left mid Q102To103 tileQ
  congr 1 <;> norm_num
private theorem right102To103 : right Q102To103=tileQ 103 := by
  unfold right mid Q102To103 tileQ
  congr 1 <;> norm_num

theorem original_roots102To103_actual_lower {q m : ℝ}
    (hq : Holds Q102To103 q) (hm : Holds M102To103 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left102To103] at hql
    exact original_root102_actual_lower hql M O R
  · rw [right102To103] at hqr
    exact original_root103_actual_lower hqr M O R

#print axioms original_roots102To103_actual_lower

def Q104To105 : QInterval := ⟨0.807175,0.81094375⟩
def M104To105 : QInterval := ⟨0.6112,0.81094375⟩
private theorem left104To105 : left Q104To105=tileQ 104 := by
  unfold left mid Q104To105 tileQ
  congr 1 <;> norm_num
private theorem right104To105 : right Q104To105=tileQ 105 := by
  unfold right mid Q104To105 tileQ
  congr 1 <;> norm_num

theorem original_roots104To105_actual_lower {q m : ℝ}
    (hq : Holds Q104To105 q) (hm : Holds M104To105 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left104To105] at hql
    exact original_root104_actual_lower hql M O R
  · rw [right104To105] at hqr
    exact original_root105_actual_lower hqr M O R

#print axioms original_roots104To105_actual_lower

def Q106To107 : QInterval := ⟨0.81094375,0.8147125⟩
def M106To107 : QInterval := ⟨0.6112,0.8147125⟩
private theorem left106To107 : left Q106To107=tileQ 106 := by
  unfold left mid Q106To107 tileQ
  congr 1 <;> norm_num
private theorem right106To107 : right Q106To107=tileQ 107 := by
  unfold right mid Q106To107 tileQ
  congr 1 <;> norm_num

theorem original_roots106To107_actual_lower {q m : ℝ}
    (hq : Holds Q106To107 q) (hm : Holds M106To107 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left106To107] at hql
    exact original_root106_actual_lower hql M O R
  · rw [right106To107] at hqr
    exact original_root107_actual_lower hqr M O R

#print axioms original_roots106To107_actual_lower

def Q108To109 : QInterval := ⟨0.8147125,0.81848125⟩
def M108To109 : QInterval := ⟨0.6112,0.81848125⟩
private theorem left108To109 : left Q108To109=tileQ 108 := by
  unfold left mid Q108To109 tileQ
  congr 1 <;> norm_num
private theorem right108To109 : right Q108To109=tileQ 109 := by
  unfold right mid Q108To109 tileQ
  congr 1 <;> norm_num

theorem original_roots108To109_actual_lower {q m : ℝ}
    (hq : Holds Q108To109 q) (hm : Holds M108To109 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left108To109] at hql
    exact original_root108_actual_lower hql M O R
  · rw [right108To109] at hqr
    exact original_root109_actual_lower hqr M O R

#print axioms original_roots108To109_actual_lower

def Q110To111 : QInterval := ⟨0.81848125,0.82225⟩
def M110To111 : QInterval := ⟨0.6112,0.82225⟩
private theorem left110To111 : left Q110To111=tileQ 110 := by
  unfold left mid Q110To111 tileQ
  congr 1 <;> norm_num
private theorem right110To111 : right Q110To111=tileQ 111 := by
  unfold right mid Q110To111 tileQ
  congr 1 <;> norm_num

theorem original_roots110To111_actual_lower {q m : ℝ}
    (hq : Holds Q110To111 q) (hm : Holds M110To111 m) (M : 0.6112≤m) (O : m≤q) (R : q≤0.8524) :
    ExactCell q m := by
  rcases box_cases hq with hql|hqr
  · rw [left110To111] at hql
    exact original_root110_actual_lower hql M O R
  · rw [right110To111] at hqr
    exact original_root111_actual_lower hqr M O R

#print axioms original_roots110To111_actual_lower

end FranklV22YZEarlyHybridShapeRoots96To111
