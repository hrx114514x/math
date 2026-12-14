import Mathlib.Algebra.Order.Floor.Ring
import Suite.FranklV22YZIntervals
import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22ShiftRatEntropy

namespace FranklV22YZEarlyOrientationTile
open FranklV22YZIntervals FranklV22YZPlaneIntervals FranklV22ShiftRatEntropy
open FranklV22ShiftEntropyConcave
set_option maxHeartbeats 5000000
set_option maxRecDepth 2000

private theorem weaken {a b : QInterval} {x : ℝ} (H : Holds a x)
    (lo : b.lo ≤ a.lo) (hi : a.hi ≤ b.hi) : Holds b x :=
  ⟨(Rat.cast_le.mpr lo).trans H.1, H.2.trans (Rat.cast_le.mpr hi)⟩

private def hbox (a : QInterval) : QInterval :=
  ⟨min (Hlo a.lo) (Hlo a.hi),
    if a.hi ≤ 1/2 then Hhi a.hi else if 1/2 ≤ a.lo then Hhi a.lo
    else FranklV22ShiftRatLog.upper 2⟩

private theorem hbox_ok {a : QInterval} {x : ℝ} (H : Holds a x)
    (a0 : 0≤a.lo) (a1 : a.hi≤1) (l : valid a.lo) (r : valid a.hi) :
    Holds (hbox a) (h x) := by
  have bounds := h_closed_interval_bounds (a.lo:ℝ) x (a.hi:ℝ)
    (Rat.cast_nonneg.mpr a0) H.1 H.2 (by exact_mod_cast a1)
  have L := bounded_h _ l
  have R := bounded_h _ r
  constructor
  · change ((min (Hlo a.lo) (Hlo a.hi):ℚ):ℝ) ≤ h x
    push_cast
    exact (min_le_min L.1 R.1).trans bounds.1
  · change h x ≤ ((if a.hi ≤ 1/2 then Hhi a.hi else if 1/2 ≤ a.lo then Hhi a.lo
       else FranklV22ShiftRatLog.upper 2 : ℚ):ℝ)
    by_cases lo : a.hi≤1/2
    · have lo' : (a.hi:ℝ)≤1/2 := by
        have b : (a.hi:ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr lo
        norm_num at b ⊢
        exact b
      rw [if_pos lo] 
      exact (bounds.2.trans_eq (if_pos lo')).trans R.2
    · have lo' : ¬(a.hi:ℝ)≤1/2 := by
        intro b
        have bb : (a.hi:ℝ) ≤ ((1/2:ℚ):ℝ) := by norm_num; exact b
        exact lo (Rat.cast_le.mp bb)
      rw [if_neg lo]
      by_cases hi : 1/2≤a.lo
      · have hi' : (1/2:ℝ)≤a.lo := by
          have b : ((1/2:ℚ):ℝ) ≤ (a.lo:ℝ) := Rat.cast_le.mpr hi
          norm_num at b ⊢
          exact b
        rw [if_pos hi]
        exact (bounds.2.trans_eq (by rw [if_neg lo',if_pos hi'])).trans L.2
      · have hi' : ¬(1/2:ℝ)≤a.lo := by
          intro b
          have bb : ((1/2:ℚ):ℝ) ≤ (a.lo:ℝ) := by norm_num; exact b
          exact hi (Rat.cast_le.mp bb)
        rw [if_neg hi]
        exact (bounds.2.trans_eq (by rw [if_neg lo',if_neg hi'])).trans
          (by simpa using (FranklV22ShiftRatLog.directed_log 2 (by native_decide) (by native_decide)).2)


private def granularity : ℚ := 1000000000
private def roundBox (a : QInterval) : QInterval :=
  ⟨(⌊a.lo * granularity⌋ : ℤ) / granularity,
   (⌈a.hi * granularity⌉ : ℤ) / granularity⟩

private theorem roundBox_ok {a : QInterval} {x : ℝ} (H : Holds a x) :
    Holds (roundBox a) x := by
  apply weaken H
  · change (⌊a.lo * granularity⌋ : ℚ) / granularity ≤ a.lo
    apply (div_le_iff₀ (show 0 < granularity by norm_num [granularity])).2
    exact Int.floor_le _
  · change a.hi ≤ (⌈a.hi * granularity⌉ : ℚ) / granularity
    apply (le_div_iff₀ (show 0 < granularity by norm_num [granularity])).2
    exact Int.le_ceil _

private theorem max_ok {a b : QInterval} {x y : ℝ} (aH : Holds a x) (bH : Holds b y) :
    Holds ⟨max a.lo b.lo,max a.hi b.hi⟩ (max x y) := by
  unfold Holds
  push_cast
  exact ⟨max_le_max aH.1 bH.1,max_le_max aH.2 bH.2⟩
private theorem min_ok {a b : QInterval} {x y : ℝ} (aH : Holds a x) (bH : Holds b y) :
    Holds ⟨min a.lo b.lo,min a.hi b.hi⟩ (min x y) := by
  unfold Holds
  push_cast
  exact ⟨min_le_min aH.1 bH.1,min_le_min aH.2 bH.2⟩

inductive Op
  | add | sub | mul | div | log | ent | max | min

private noncomputable def Op.r (o : Op) (x y : ℝ) : ℝ :=
  match o with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .log => Real.log x
  | .ent => h x
  | .max => Max.max x y
  | .min => Min.min x y

private def Op.val (o : Op) (a b : QInterval) : Option QInterval :=
  match o with
  | .add => some (roundBox (FranklV22YZIntervals.add a b))
  | .sub => some (roundBox (FranklV22YZIntervals.sub a b))
  | .mul => some (roundBox (FranklV22YZIntervals.mul a b))
  | .div => if 0<b.lo then some (roundBox (FranklV22YZIntervals.div a b)) else none
  | .log => if validLog a.lo ∧ validLog a.hi then some (roundBox (logQ a)) else none
  | .ent => if 0≤a.lo ∧ a.hi≤1 ∧ valid a.lo ∧ valid a.hi then some (roundBox (hbox a)) else none
  | .max => some (roundBox ⟨Max.max a.lo b.lo,Max.max a.hi b.hi⟩)
  | .min => some (roundBox ⟨Min.min a.lo b.lo,Min.min a.hi b.hi⟩)

private theorem Op.val_ok (o : Op) {a b c : QInterval} {x y : ℝ}
    (A : Holds a x) (B : Holds b y) (H : o.val a b = some c) :
    Holds c (o.r x y) := by
  cases o
  · exact (Option.some.inj H) ▸ roundBox_ok (add_ok A B)
  · exact (Option.some.inj H) ▸ roundBox_ok (sub_ok A B)
  · exact (Option.some.inj H) ▸ roundBox_ok (mul_ok A B)
  · simp only [Op.val] at H
    split at H
    next hp => exact (Option.some.inj H) ▸ roundBox_ok (div_ok A B hp)
    next => contradiction
  · simp only [Op.val] at H
    split at H
    next hp => exact (Option.some.inj H) ▸ roundBox_ok (log_ok A hp.1.1 hp.2.1 hp.1.2 hp.2.2)
    next => contradiction
  · simp only [Op.val] at H
    split at H
    next hp => exact (Option.some.inj H) ▸ roundBox_ok (hbox_ok A hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
    next => contradiction
  · exact (Option.some.inj H) ▸ roundBox_ok (max_ok A B)
  · exact (Option.some.inj H) ▸ roundBox_ok (min_ok A B)

inductive Instr
  | q | m | const (v : ℚ) | apply (op : Op) (i j : ℕ)

private def getOr {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a::_, 0 => a
  | _::as, i+1 => getOr d as i

private theorem get_ok {as : List QInterval} {xs : List ℝ}
    (H : List.Forall₂ Holds as xs) (i : ℕ) :
    Holds (getOr (point 0) as i) (getOr (0:ℝ) xs i) := by
  induction H generalizing i with
  | nil => simpa [getOr] using point_ok 0
  | cons hA _ ih =>
    cases i with
    | zero => exact hA
    | succ j => exact ih j

private def stepQ (q m : QInterval) (as : List QInterval) : Instr → Option QInterval
  | .q => some q
  | .m => some m
  | .const k => some (point k)
  | .apply o i j => o.val (getOr (point 0) as i) (getOr (point 0) as j)

private noncomputable def stepR (q m : ℝ) (xs : List ℝ) : Instr → ℝ
  | .q => q
  | .m => m
  | .const k => k
  | .apply o i j => o.r (getOr 0 xs i) (getOr 0 xs j)

private theorem step_ok {Q M : QInterval} {q m : ℝ} (hq : Holds Q q) (hm : Holds M m)
    {as : List QInterval} {xs : List ℝ} (h : List.Forall₂ Holds as xs)
    (ι : Instr) {b : QInterval} (hb : stepQ Q M as ι = some b) :
    Holds b (stepR q m xs ι) := by
  cases ι with
  | q => exact (Option.some.inj hb) ▸ hq
  | m => exact (Option.some.inj hb) ▸ hm
  | const k => exact (Option.some.inj hb) ▸ point_ok k
  | apply o i j => exact o.val_ok (get_ok h i) (get_ok h j) hb

def runQ (q m : QInterval) : List Instr → List QInterval → Option (List QInterval)
  | [], as => some as
  | i::is, as => (stepQ q m as i).bind (fun a => runQ q m is (a::as))

noncomputable def runR (q m : ℝ) : List Instr → List ℝ → List ℝ
  | [], xs => xs
  | i::is, xs => runR q m is (stepR q m xs i :: xs)

theorem run_ok (is : List Instr) {Q M : QInterval} {q m : ℝ}
    (hq : Holds Q q) (hm : Holds M m) {as bs : List QInterval} {xs : List ℝ}
    (h : List.Forall₂ Holds as xs) (hb : runQ Q M is as = some bs) :
    List.Forall₂ Holds bs (runR q m is xs) := by
  induction is generalizing as xs with
  | nil =>
    have hh : as = bs := Option.some.inj hb
    exact hh ▸ h
  | cons i is ih =>
    change (stepQ Q M as i).bind (fun a => runQ Q M is (a::as)) = some bs at hb
    cases H : stepQ Q M as i with
    | none => simp [H] at hb
    | some a =>
      rw [H] at hb
      exact ih (List.Forall₂.cons (step_ok hq hm h i H) h) hb


def originalOrientationInstructions : List Instr := [
.q,
.m,
.const 1,
.const 2,
.const 0.6112,
.const 9.55,
.const 0.2224,
.const 0.03,
.const 0.97,
.const 0.25,
.const 0.125,
.apply .log 7 7,
.apply .mul 7 7,
.apply .mul 12 12,
.apply .mul 12 12,
.apply .ent 10 10,
.apply .ent 14 14,
.apply .ent 16 16,
.apply .ent 5 5,
.apply .ent 5 5,
.const 0.5,
.apply .sub 0 8,
.apply .sub 17 9,
.apply .div 1 0,
.const 0.014,
.apply .sub 1 0,
.apply .ent 16 16,
.apply .ent 16 16,
.apply .mul 20 1,
.apply .mul 20 1,
.apply .add 1 0,
.apply .div 0 19,
.apply .mul 24 22,
.apply .mul 24 22,
.apply .add 1 0,
.apply .add 32 28,
.apply .mul 1 0,
.apply .div 0 30,
.apply .sub 0 35,
.apply .add 33 0,
.apply .sub 0 8,
.apply .div 39 40,
.apply .mul 0 0,
.apply .mul 1 25,
.apply .sub 27 0,
.apply .mul 2 25,
.apply .sub 0 2,
.apply .sub 28 31,
.apply .sub 1 0,
.apply .add 48 48,
.apply .mul 0 40,
.apply .mul 50 50,
.apply .mul 48 42,
.apply .sub 50 0,
.apply .mul 2 0,
.apply .add 4 0,
.apply .ent 0 0,
.apply .add 56 56,
.apply .mul 0 47,
.apply .mul 58 58,
.apply .mul 56 49,
.apply .sub 58 0,
.apply .mul 2 0,
.apply .add 4 0,
.apply .ent 0 0,
.apply .mul 57 8,
.apply .mul 57 1,
.apply .add 1 0,
.apply .mul 25 0,
.apply .mul 65 27,
.apply .sub 67 28,
.apply .mul 1 0,
.apply .mul 62 71,
.apply .ent 0 0,
.apply .mul 63 73,
.apply .ent 0 0,
.apply .mul 68 2,
.apply .mul 68 1,
.apply .add 1 0,
.apply .mul 7 0,
.apply .add 11 0,
.apply .mul 77 49,
.apply .sub 0 79,
.apply .mul 38 0,
.apply .add 79 79,
.apply .mul 0 75,
.apply .mul 81 81,
.apply .mul 83 77,
.apply .sub 85 0,
.apply .mul 2 0,
.apply .add 4 0,
.apply .ent 0 0,
.apply .add 87 87,
.apply .mul 0 82,
.apply .mul 89 89,
.apply .mul 91 84,
.apply .sub 93 0,
.apply .mul 2 0,
.apply .add 4 0,
.apply .ent 0 0,
.apply .mul 92 8,
.apply .mul 92 1,
.apply .add 1 0,
.apply .sub 0 87,
.apply .add 20 0,
.apply .add 0 88,
.apply .mul 57 67,
.apply .sub 1 0,
.apply .ent 93 93,
.apply .sub 0 63,
.apply .mul 0 78,
.apply .add 30 0,
.apply .sub 4 0,
.apply .ent 98 98,
.apply .mul 88 112,
.apply .sub 112 89,
.apply .mul 0 101,
.apply .add 2 0,
.apply .ent 0 0,
.apply .mul 93 102,
.apply .sub 1 0,
.apply .sub 118 95,
.apply .mul 0 8,
.apply .sub 2 0,
.apply .mul 98 119,
.apply .sub 122 99,
.apply .mul 0 113,
.apply .add 2 0,
.apply .ent 0 0,
.apply .mul 103 113,
.apply .sub 1 0,
.apply .sub 128 105,
.apply .mul 0 113,
.apply .sub 2 0,
.apply .sub 10 0,
.apply .mul 128 0,
.apply .add 87 0,
.apply .mul 131 0,
.apply .sub 0 25,
.const 0.01746,
.apply .mul 95 0,
.apply .add 2 0,
.apply .sub 139 100,
.const 0.045,
.apply .mul 1 0,
.apply .add 3 0,
.const 0.000072,
.apply .add 1 0,
.const 0,
.apply .sub 146 148,
.apply .log 0 0,
.apply .sub 2 0,
.apply .sub 149 138,
.apply .log 0 0,
.apply .div 0 153,
.apply .add 3 0,
.const 0,
.apply .mul 147 156,
.apply .sub 155 0,
.apply .log 0 0,
.apply .sub 3 0,
.const 0,
.apply .mul 151 161,
.apply .sub 160 0,
.apply .log 0 0,
.apply .sub 3 0,
.apply .mul 158 5,
.apply .mul 158 1,
.apply .add 1 0,
.apply .div 0 13,
.apply .sub 167 160,
.apply .mul 170 0,
.apply .add 162 0,
.apply .div 163 0,
.apply .log 0 0,
.apply .mul 165 0,
.apply .sub 173 166,
.apply .sub 174 167,
.apply .sub 175 5,
.apply .div 1 0,
.apply .log 0 0,
.apply .mul 4 0,
.apply .add 6 0,
.apply .sub 180 172,
.apply .mul 183 0,
.apply .add 174 0,
.apply .div 175 0,
.apply .log 0 0,
.apply .mul 177 0,
.apply .sub 186 178,
.apply .sub 187 179,
.apply .sub 188 5,
.apply .div 1 0,
.apply .log 0 0,
.apply .mul 4 0,
.apply .add 6 0,
.apply .mul 188 13,
.apply .mul 188 1,
.apply .add 1 0,
.apply .div 0 43,
.apply .sub 197 190,
.apply .mul 0 0,
.apply .mul 0 0,
.apply .mul 189 0,
.apply .mul 194 203,
.apply .sub 202 0,
.apply .mul 0 0,
.apply .div 3 0,
.apply .sub 205 197,
.apply .mul 0 0,
.apply .mul 0 0,
.apply .mul 197 0,
.apply .mul 201 211,
.apply .sub 210 0,
.apply .mul 0 0,
.apply .div 3 0,
.apply .mul 208 8,
.apply .mul 208 1,
.apply .add 1 0,
.apply .div 0 63,
.const 0.09,
.apply .ent 220 220,
.apply .div 0 221,
.apply .ent 2 2,
.apply .div 0 3,
.apply .sub 0 2,
.const 0.5,
.apply .div 6 226,
.apply .sub 225 0,
.apply .div 8 77,
.apply .mul 0 4,
.apply .sub 2 0,
.apply .mul 5 0,
.apply .mul 232 12,
.apply .ent 0 0,
.apply .div 0 1,
.apply .ent 222 222,
.apply .div 0 223,
.apply .sub 2 0,
.const 0,
.apply .sub 0 86,
.apply .mul 240 89,
.apply .div 1 0,
.apply .mul 0 17,
.apply .sub 5 0,
.apply .div 12 0,
.apply .sub 243 244,
.apply .mul 245 0,
.apply .div 203 244,
.apply .sub 1 0,
.apply .div 249 98,
.apply .mul 0 1,
.apply .add 250 0,
.apply .mul 212 0,
.apply .sub 54 84,
.apply .mul 253 0,
.apply .add 86 0,
.apply .mul 253 0,
.apply .sub 4 0,
.apply .mul 39 9,
.apply .add 1 0,
.apply .sub 0 15,
.const 0,
.apply .sub 260 261,
.apply .add 261 262,
.apply .div 1 0,
.apply .mul 262 264,
.apply .add 264 225,
.apply .div 1 0,
.apply .sub 266 0,
.apply .sub 267 269,
.apply .add 268 270,
.apply .div 1 0,
.apply .sub 272 271,
.apply .sub 271 273,
.apply .mul 273 0,
.apply .div 2 0,
.apply .add 273 0,
.apply .log 0 0,
.apply .div 0 265,
.apply .sub 14 7,
.apply .mul 1 0,
.apply .log 9 9,
.apply .log 13 13,
.apply .sub 1 0,
.apply .mul 12 0,
.apply .sub 283 13,
.apply .sub 284 14,
.apply .log 0 0,
.apply .sub 286 19,
.apply .log 0 0,
.apply .sub 2 0,
.apply .mul 5 0,
.apply .add 7 0,
.apply .mul 280 280,
.apply .div 1 0,
.apply .mul 292 282,
.apply .mul 0 1,
.apply .sub 16 0,
.apply .sub 296 285,
.apply .mul 296 0,
.apply .mul 0 5,
.apply .add 0 20,
.apply .mul 23 37,
.apply .div 0 302,
.apply .add 2 0,
.apply .mul 0 274,
.apply .div 0 303,
.apply .sub 267 0,
.apply .mul 29 277,
.apply .sub 14 11,
.apply .mul 0 279,
.apply .mul 16 280,
.apply .mul 3 3,
.const 8,
.apply .mul 0 6,
.apply .div 2 0,
.apply .sub 316 315,
.apply .mul 316 0,
.apply .mul 315 9,
.apply .add 317 318,
.apply .div 1 0,
.apply .add 0 10,
.apply .mul 321 321,
.apply .div 7 0,
.apply .add 2 0,
.apply .mul 322 16,
.apply .mul 325 325,
.apply .add 326 0,
.apply .mul 325 327,
.apply .mul 0 329,
.apply .sub 2 0,
.apply .mul 5 0,
.apply .add 330 331,
.apply .div 1 0,
.apply .mul 331 23,
.apply .mul 0 334,
.apply .mul 0 336,
.apply .sub 3 0,
.apply .mul 335 22,
.apply .mul 0 21,
.apply .mul 339 339,
.apply .div 1 0,
.apply .sub 4 0,
.const 4,
.apply .mul 0 32,
.apply .mul 0 344,
.apply .mul 0 333,
.apply .mul 0 347,
.apply .add 5 0,
.const 0.088906,
.apply .div 306 347,
.apply .sub 0 33,
.apply .sub 350 352,
.apply .mul 352 0,
.apply .sub 352 4,
.apply .mul 5 0,
.apply .sub 2 0,
.apply .min 5 0,
.apply .max 96 0,
.apply .mul 34 0,
.apply .sub 0 11,
.apply .mul 358 0,
.apply .sub 360 362,
.apply .div 1 0,
.apply .mul 39 46,
.apply .add 0 16,
.const 0.48,
.apply .div 1 0,
.apply .max 106 4,
.apply .max 0 1,
.apply .sub 368 328,
.apply .log 102 102,
.apply .log 107 107,
.apply .sub 1 0,
.apply .mul 105 0,
.apply .sub 373 106,
.apply .sub 374 107,
.apply .log 0 0,
.apply .sub 376 113,
.apply .log 0 0,
.apply .sub 2 0,
.apply .mul 5 0,
.apply .add 7 0,
.apply .mul 12 0,
.apply .sub 382 371,
.apply .mul 343 0,
.apply .log 114 114,
.apply .log 122 122,
.apply .sub 1 0,
.apply .mul 117 0,
.apply .sub 388 118,
.apply .sub 389 119,
.apply .log 0 0,
.apply .sub 391 128,
.apply .log 0 0,
.apply .sub 2 0,
.apply .mul 5 0,
.apply .add 7 0,
.apply .mul 12 0,
.apply .add 15 0,
.apply .mul 0 369,
.apply .sub 401 400,
.apply .mul 0 0,
.apply .mul 87 0,
.apply .sub 3 0,
.apply .add 258 0,
.apply .sub 145 36
]
def rateBox : QInterval := ⟨0.622539999,0.622540001⟩
def meanBox : QInterval := ⟨0.61120,0.611200001⟩
noncomputable def recordOutputs (q m : ℝ) : ℝ×ℝ×ℝ×ℝ×ℝ×ℝ×ℝ :=
  let Z := runR q m originalOrientationInstructions []
  ⟨getOr 0 Z 1,getOr 0 Z 0,getOr 0 Z 99,getOr 0 Z 82,getOr 0 Z 260,getOr 0 Z 364,getOr 0 Z 158⟩

def clipCheck : Bool :=
  match runQ rateBox meanBox originalOrientationInstructions [] with
  | none => false
  | some Z =>
    let r := getOr (point 0) Z
    decide (0.000001 < (r 1).lo ∧ 0.895 < (r 0).lo ∧
      8.38 < (r 99).lo ∧ 1.63 < (r 82).lo ∧
      (r 260).hi < -0.001 ∧ 0.30 < (r 364).lo ∧ 0 < (r 158).lo)
theorem clipCheck_pass : clipCheck = true := by native_decide

theorem actual_062254_early_orientation_tile (q m : ℝ)
    (Q : Holds rateBox q) (M : Holds meanBox m) :
    let R := recordOutputs q m
    0.000001<R.1 ∧ 0.895<R.2.1 ∧ 8.38<R.2.2.1 ∧ 1.63<R.2.2.2.1 ∧
      R.2.2.2.2.1 < -0.001 ∧ 0.30<R.2.2.2.2.2.1 ∧ 0<R.2.2.2.2.2.2 := by
  have C := clipCheck_pass
  unfold clipCheck at C
  cases H : runQ rateBox meanBox originalOrientationInstructions [] with
  | none => simp [H] at C
  | some Z =>
    rw [H] at C
    have R := run_ok originalOrientationInstructions Q M List.Forall₂.nil H
    obtain ⟨A,B,D,E,F,G,I⟩ := of_decide_eq_true C
    dsimp [recordOutputs]
    exact ⟨(Rat.cast_lt.mpr A).trans_le (get_ok R 1).1,
      (Rat.cast_lt.mpr B).trans_le (get_ok R 0).1,
      (Rat.cast_lt.mpr D).trans_le (get_ok R 99).1,
      (Rat.cast_lt.mpr E).trans_le (get_ok R 82).1,
      (get_ok R 260).2.trans_lt (by simpa only [Rat.cast_neg,Rat.cast_ofScientific] using Rat.cast_lt.mpr F),
      (Rat.cast_lt.mpr G).trans_le (get_ok R 364).1,
      (by simpa only [Rat.cast_zero] using (Rat.cast_lt.mpr I).trans_le (get_ok R 158).1)⟩

end FranklV22YZEarlyOrientationTile
#print axioms FranklV22YZEarlyOrientationTile.actual_062254_early_orientation_tile
#print axioms FranklV22YZEarlyOrientationTile.run_ok
