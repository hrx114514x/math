import Mathlib.Algebra.Order.Floor.Ring
import Suite.FranklV22YZEarlyTangent
import Suite.FranklV22YZIntervals
import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22ShiftRatEntropy

namespace FranklV22YZEarlyDirectedFull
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

inductive Op
  | add | sub | mul | div | log | ent

private noncomputable def Op.r (o : Op) (x y : ℝ) : ℝ :=
  match o with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .log => Real.log x
  | .ent => h x

private def Op.val (o : Op) (a b : QInterval) : Option QInterval :=
  match o with
  | .add => some (roundBox (FranklV22YZIntervals.add a b))
  | .sub => some (roundBox (FranklV22YZIntervals.sub a b))
  | .mul => some (roundBox (FranklV22YZIntervals.mul a b))
  | .div => if 0<b.lo then some (roundBox (FranklV22YZIntervals.div a b)) else none
  | .log => if validLog a.lo ∧ validLog a.hi then some (roundBox (logQ a)) else none
  | .ent => if 0≤a.lo ∧ a.hi≤1 ∧ valid a.lo ∧ valid a.hi then some (roundBox (hbox a)) else none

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

def official : List Instr := [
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
.apply .sub 0 15
]

noncomputable def officialData (q m : ℝ) : ℝ×ℝ×ℝ×ℝ :=
  let xs := runR q m official []
  ⟨getOr 0 xs 114, getOr 0 xs 0, getOr 0 xs 218, getOr 0 xs 12⟩

def qData (q m : QInterval) : Option (QInterval×QInterval×QInterval×QInterval) :=
  (runQ q m official []).map fun as =>
    ⟨getOr (point 0) as 114, getOr (point 0) as 0, getOr (point 0) as 218, getOr (point 0) as 12⟩

theorem actual_qData {Q M : QInterval} {q m : ℝ} (hq : Holds Q q) (hm : Holds M m)
    {a b c d : QInterval} (H : qData Q M = some (a,b,c,d)) :
    Holds a (officialData q m).1 ∧ Holds b (officialData q m).2.1 ∧
    Holds c (officialData q m).2.2.1 ∧ Holds d (officialData q m).2.2.2 := by
  unfold qData at H
  cases E : runQ Q M official [] with
  | none => simp [E] at H
  | some bs =>
    have hh := run_ok official hq hm List.Forall₂.nil E
    rw [E] at H
    rcases Option.some.inj H with ⟨⟩
    exact ⟨get_ok hh _,get_ok hh _,get_ok hh _,get_ok hh _⟩

def test : Bool := match qData ⟨0.8799,0.8801⟩ ⟨0.8499,0.8501⟩ with
  | none => false
  | some (a,b,c,d) => decide (a.lo > 1.45 ∧ b.lo > 0.53 ∧ c.lo > 0.295 ∧ 0 < d.lo)
theorem compiled_test : test = true := by native_decide

def mid (a : QInterval) : ℚ := (a.lo+a.hi)/2
def left (a : QInterval) : QInterval := ⟨a.lo,mid a⟩
def right (a : QInterval) : QInterval := ⟨mid a,a.hi⟩

theorem box_cases {a : QInterval} {x : ℝ} (h : Holds a x) :
    Holds (left a) x ∨ Holds (right a) x := by
  rcases le_total x (mid a : ℝ) with h' | h'
  · exact Or.inl ⟨h.1,h'⟩
  · exact Or.inr ⟨h',h.2⟩

def closedHigh (q m : QInterval) : Bool :=
  if q.hi<m.lo then true else
    match qData q m with
    | none => false
    | some (A,B,C,D) =>
      decide (C.hi < 0.295 ∨ (0<A.lo+min 0 B.lo ∧ 0<D.lo))

theorem closedHigh_ok {Q M : QInterval} {q m : ℝ} (hQ : Holds Q q) (hM : Holds M m)
    (hmq : m≤q) (he : 0.295≤(officialData q m).2.2.1) (h : closedHigh Q M = true) :
    0<(officialData q m).1+min 0 (officialData q m).2.1 ∧ 0<(officialData q m).2.2.2 := by
  have hroom : ¬Q.hi<M.lo := by
    intro contra
    have C : (Q.hi:ℝ)<(M.lo:ℝ) := Rat.cast_lt.mpr contra
    exact (not_lt_of_ge (hM.1.trans (hmq.trans hQ.2))) C
  unfold closedHigh at h
  rw [if_neg hroom] at h
  cases H : qData Q M with
  | none => simp [H] at h
  | some row =>
    obtain ⟨A,B,C,D⟩ := row
    rw [H] at h
    have R := actual_qData hQ hM H
    rcases of_decide_eq_true h with hc | ⟨a,d⟩
    · have C' : (C.hi:ℝ)<((0.295:ℚ):ℝ) := Rat.cast_lt.mpr hc
      rw [Rat.cast_ofScientific] at C'
      exact (not_lt_of_ge (he.trans R.2.2.1.2) C').elim
    · exact ⟨by
        have P : (0:ℝ)<((A.lo+min 0 B.lo:ℚ):ℝ) := Rat.cast_pos.mpr a
        push_cast at P
        exact P.trans_le (add_le_add R.1.1 (min_le_min le_rfl R.2.1.1)),
        (Rat.cast_pos.mpr d).trans_le R.2.2.2.1⟩

def coverHigh : ℕ → QInterval → QInterval → Bool
  | 0,q,m => closedHigh q m
  | n+1,q,m => if closedHigh q m then true else
      if m.hi-m.lo ≤ q.hi-q.lo then coverHigh n (left q) m && coverHigh n (right q) m
      else coverHigh n q (left m) && coverHigh n q (right m)

theorem coverHigh_ok (n : ℕ) {Q M : QInterval} {q m : ℝ} (hQ : Holds Q q) (hM : Holds M m)
    (hmq : m≤q) (he : 0.295≤(officialData q m).2.2.1) (h : coverHigh n Q M = true) :
    0<(officialData q m).1+min 0 (officialData q m).2.1 ∧ 0<(officialData q m).2.2.2 := by
  induction n generalizing Q M with
  | zero => exact closedHigh_ok hQ hM hmq he h
  | succ n ih =>
    simp only [coverHigh] at h
    split at h
    next hclosed => exact closedHigh_ok hQ hM hmq he hclosed
    next hopen =>
      split at h
      · have hh := Bool.and_eq_true_iff.mp h
        rcases box_cases hQ with l|r
        · exact ih l hM hh.1
        · exact ih r hM hh.2
      · have hh := Bool.and_eq_true_iff.mp h
        rcases box_cases hM with l|r
        · exact ih hQ l hh.1
        · exact ih hQ r hh.2



theorem actual_fitted_entropy_eq (q m : ℝ) : (officialData q m).2.2.1 = m/q*h q := by
  rfl

private theorem bitEntropy_eq_h (x : ℝ) : FranklV10MaskedConstants.bitEntropy x = h x := by
  unfold FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm h
  ring

private theorem A0_decreasing {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y<1) :
    FranklV22YZEarlyTangent.A0 y ≤ FranklV22YZEarlyTangent.A0 x := by
  rcases eq_or_lt_of_le hxy with rfl | H
  · exact le_rfl
  have CX : ContinuousOn FranklV22YZEarlyTangent.A0 (Set.Icc x y) := fun p hp =>
    (FranklV22YZEarlyTangent.A0_derivative p ⟨hx.trans_le hp.1,hp.2.trans_lt hy⟩).continuousAt.continuousWithinAt
  have DX : DifferentiableOn ℝ FranklV22YZEarlyTangent.A0 (Set.Ioo x y) := fun p hp =>
    (FranklV22YZEarlyTangent.A0_derivative p ⟨hx.trans hp.1,hp.2.trans hy⟩).differentiableAt.differentiableWithinAt
  obtain ⟨p,hp,E⟩ := exists_deriv_eq_slope FranklV22YZEarlyTangent.A0 H CX DX
  have hp' : p ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.trans hp.1,hp.2.trans hy⟩
  rw [(FranklV22YZEarlyTangent.A0_derivative _ hp').deriv] at E
  have nonpos : Real.log (1-p) / p^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (by linarith [hp'.2]) (by linarith [hp'.1])) (sq_nonneg p)
  by_contra! HH
  have K := div_pos (sub_pos.mpr HH) (sub_pos.mpr H)
  rw [← E] at K
  exact (not_lt_of_ge nonpos) K

def fitFloor (q : QInterval) : ℚ :=
  if 0 < q.lo ∧ valid q.lo ∧ 0 < Hhi q.lo then
    (roundBox (point (0.295*q.lo/Hhi q.lo))).lo else 0

def cropped (q m : QInterval) : QInterval :=
  ⟨max m.lo (fitFloor q),min m.hi q.hi⟩

theorem cropped_ok {Q M : QInterval} {q m : ℝ} (HQ : Holds Q q) (HM : Holds M m)
    (hQ0 : 0<Q.lo) (hQ1 : Q.hi<1) (hM0 : 0≤M.lo) (hmq : m≤q)
    (he : 0.295≤(officialData q m).2.2.1) : Holds (cropped Q M) m := by
  have hMo : 0≤m := (Rat.cast_nonneg.mpr hM0).trans HM.1
  have L0 : 0<(Q.lo:ℝ) := Rat.cast_pos.mpr hQ0
  have q0 : 0<q := L0.trans_le HQ.1
  have q1 : q<1 := HQ.2.trans_lt (by exact_mod_cast hQ1)
  unfold Holds cropped
  push_cast
  refine ⟨max_le HM.1 ?_,le_min HM.2 (hmq.trans HQ.2)⟩
  unfold fitFloor
  split
  next hcond =>
    have hhi : 0<(Hhi Q.lo:ℝ) := Rat.cast_pos.mpr hcond.2.2
    have B := (bounded_h _ hcond.2.1).2
    have LA := A0_decreasing L0 HQ.1 q1
    unfold FranklV22YZEarlyTangent.A0 at LA
    rw [bitEntropy_eq_h,bitEntropy_eq_h] at LA
    have UP := LA.trans (div_le_div_of_nonneg_right B L0.le)
    rw [actual_fitted_entropy_eq] at he
    have hh : (0.295:ℝ)≤m*((Hhi Q.lo:ℝ)/(Q.lo:ℝ)) := by
      calc
        _ ≤ m/q*h q := he
        _ = m*(h q/q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left UP hMo
    have rh : ((0.295*Q.lo/Hhi Q.lo:ℚ):ℝ)≤m := by
      push_cast
      apply (div_le_iff₀ hhi).2
      rw [← mul_div_assoc] at hh
      exact (le_div_iff₀ L0).1 hh
    exact (roundBox_ok (point_ok _)).1.trans rh
  next => simpa using hMo


def coverCropped : ℕ → QInterval → QInterval → Bool
  | 0,q,m => let mm := cropped q m
      if mm.hi<mm.lo then true else closedHigh q mm
  | n+1,q,m => let mm := cropped q m
      if mm.hi<mm.lo then true else if closedHigh q mm then true else
        if mm.hi-mm.lo ≤ q.hi-q.lo then
          coverCropped n (left q) mm && coverCropped n (right q) mm
        else coverCropped n q (left mm) && coverCropped n q (right mm)

theorem coverCropped_ok (n : ℕ) {Q M : QInterval} {q m : ℝ} (hQ : Holds Q q) (hM : Holds M m)
    (hQ0 : 0<Q.lo) (hQ1 : Q.hi<1) (hM0 : 0≤M.lo)
    (hmq : m≤q) (he : 0.295≤(officialData q m).2.2.1) (h : coverCropped n Q M = true) :
    0<(officialData q m).1+min 0 (officialData q m).2.1 ∧ 0<(officialData q m).2.2.2 := by
  induction n generalizing Q M with
  | zero =>
    have mm0 : 0≤(cropped Q M).lo := hM0.trans (le_max_left _ _)
    have boxOK := cropped_ok hQ hM hQ0 hQ1 hM0 hmq he
    have mmNE : ¬(cropped Q M).hi < (cropped Q M).lo := by
      intro N
      exact (not_lt_of_ge (boxOK.1.trans boxOK.2)) (Rat.cast_lt.mpr N)
    have qLR : Q.lo≤Q.hi := Rat.cast_le.mp (hQ.1.trans hQ.2)
    have mLR : (cropped Q M).lo≤(cropped Q M).hi := Rat.cast_le.mp (boxOK.1.trans boxOK.2)
    exact closedHigh_ok hQ boxOK hmq he (by simpa [coverCropped,mmNE] using h)
  | succ n ih =>
    have mm0 : 0≤(cropped Q M).lo := hM0.trans (le_max_left _ _)
    have boxOK := cropped_ok hQ hM hQ0 hQ1 hM0 hmq he
    have mmNE : ¬(cropped Q M).hi < (cropped Q M).lo := by
      intro N
      exact (not_lt_of_ge (boxOK.1.trans boxOK.2)) (Rat.cast_lt.mpr N)
    have qLR : Q.lo≤Q.hi := Rat.cast_le.mp (hQ.1.trans hQ.2)
    have mLR : (cropped Q M).lo≤(cropped Q M).hi := Rat.cast_le.mp (boxOK.1.trans boxOK.2)
    simp only [coverCropped,if_neg mmNE] at h
    split at h
    next hclosed => exact closedHigh_ok hQ boxOK hmq he hclosed
    next hopen =>
      have hLQ : (left Q).hi < 1 := by change mid Q < 1; unfold mid; linarith
      have hRQ : 0 < (right Q).lo := by change 0 < mid Q; unfold mid; linarith
      have hRM : 0 ≤ (right (cropped Q M)).lo := by
        change 0 ≤ mid (cropped Q M)
        unfold mid
        linarith
      split at h
      · have hh := Bool.and_eq_true_iff.mp h
        rcases box_cases hQ with l|r
        · exact ih l boxOK hQ0 hLQ mm0 hh.1
        · exact ih r boxOK hRQ hQ1 mm0 hh.2
      · have hh := Bool.and_eq_true_iff.mp h
        rcases box_cases boxOK with l|r
        · exact ih hQ l hQ0 hQ1 mm0 hh.1
        · exact ih hQ r hQ0 hQ1 hRM hh.2


noncomputable def exactContrast (q m : ℝ) : ℝ :=
  max 0 (m*(h (q*m)/(q*m)-h (q*q)/(q*q)))

noncomputable def paid (q m : ℝ) : ℝ :=
  (officialData q m).1 + min 0 (officialData q m).2.1 * exactContrast q m

private theorem contrast_le_one (q m : ℝ) (hm : 0<m) (hq : 0.8524≤q)
    (hmq : m≤q) (hq1 : q≤1) : exactContrast q m ≤ 1 := by
  have q0 : 0<q := by linarith
  have hh : 0≤h (q*q) := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact Real.binEntropy_nonneg (mul_nonneg q0.le q0.le)
      (by nlinarith [mul_nonneg q0.le (sub_nonneg.mpr hq1)])
  have C : m*(h (q*m)/(q*m)-h (q*q)/(q*q)) ≤ h (q*m)/q := by
    have e : m*(h (q*m)/(q*m)) = h (q*m)/q := by field_simp [hm.ne',q0.ne'] <;> ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (div_nonneg hh (mul_nonneg q0.le q0.le))) hm.le
  unfold exactContrast
  apply max_le (by norm_num)
  apply C.trans
  apply (div_le_iff₀ q0).2
  rw [FranklV22ShiftLateScalar.h_eq_bin,one_mul]
  apply Real.binEntropy_le_log_two.trans
  have b : (FranklV22ShiftRatLog.upper 2:ℝ) < 0.7 := by
    rw [← Rat.cast_ofScientific]
    exact Rat.cast_lt.mpr (by native_decide)
  have H : Real.log 2 ≤ (FranklV22ShiftRatLog.upper 2:ℝ) := by
    simpa using (FranklV22ShiftRatLog.directed_log 2 (by native_decide) (by native_decide)).2
  exact (H.trans b.le).trans (by linarith)

theorem paid_from_generic (q m : ℝ) (hm : 0<m) (hq : 0.8524≤q)
    (hmq : m≤q) (hq1 : q≤1)
    (hf : 0<(officialData q m).1+min 0 (officialData q m).2.1) : 0<paid q m := by
  apply hf.trans_le
  unfold paid
  refine add_le_add_left ?_ _
  have L := mul_le_mul_of_nonpos_left (contrast_le_one q m hm hq hmq hq1)
    (min_le_left 0 (officialData q m).2.1)
  simpa using L


set_option maxHeartbeats 10000000 in
theorem official_upper_band_native :
    coverCropped 28 ⟨0.8524,0.91324⟩ ⟨0.6112,0.91324⟩ = true := by
  native_decide

/-- Original B.5 higher fitted band, with the exact weaker contrast correction
instead of the record's optional derivative cap. No fitted bounds are hypotheses. -/
theorem actual_original_early_upper_band (q m : ℝ)
    (Q : Holds ⟨0.8524,0.91324⟩ q) (M : Holds ⟨0.6112,0.91324⟩ m)
    (hmq : m≤q) (he : 0.295≤m/q*h q) :
    0<paid q m ∧ 0<(officialData q m).2.2.2 := by
  have E := coverCropped_ok 28 Q M (by native_decide) (by native_decide)
    (by native_decide) hmq (by rw [actual_fitted_entropy_eq]; exact he) official_upper_band_native
  have QM := Q.1
  have MQ := M.1
  push_cast at QM MQ
  exact ⟨paid_from_generic q m (by linarith) (by linarith) hmq
     (Q.2.trans (by norm_num)) E.1, E.2⟩

end FranklV22YZEarlyDirectedFull
#print axioms FranklV22YZEarlyDirectedFull.actual_original_early_upper_band
#print axioms FranklV22YZEarlyDirectedFull.coverCropped_ok
