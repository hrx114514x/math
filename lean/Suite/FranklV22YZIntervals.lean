import Suite.FranklV22ShiftRatLog
namespace FranklV22YZIntervals
open Real
structure QInterval where
  lo : ℚ
  hi : ℚ
def Holds (a : QInterval) (x : ℝ) : Prop := (a.lo:ℝ)≤x ∧ x≤(a.hi:ℝ)
def point (a : ℚ) : QInterval := ⟨a,a⟩
def add (a b : QInterval) : QInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : QInterval) : QInterval := ⟨-a.hi,-a.lo⟩
def sub (a b : QInterval) : QInterval := add a (neg b)
def mul (a b : QInterval) : QInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def inv (a : QInterval) : QInterval := ⟨1/a.hi,1/a.lo⟩
def div (a b : QInterval) : QInterval := mul a (inv b)
def logQ (a : QInterval) : QInterval :=
  ⟨FranklV22ShiftRatLog.lower a.lo,FranklV22ShiftRatLog.upper a.hi⟩
theorem point_ok (a : ℚ) : Holds (point a) (a:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_ok {a b : QInterval} {x y : ℝ} (hA : Holds a x) (hB : Holds b y) :
    Holds (add a b) (x+y) := by
  unfold Holds add
  push_cast
  exact ⟨add_le_add hA.1 hB.1,add_le_add hA.2 hB.2⟩
theorem neg_ok {a : QInterval} {x : ℝ} (h : Holds a x) : Holds (neg a) (-x) := by
  unfold Holds neg
  push_cast
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem sub_ok {a b : QInterval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (sub a b) (x-y) := by simpa [sub,sub_eq_add_neg] using add_ok ha (neg_ok hb)
private theorem factor_bounds {l x r : ℝ} (hl : l≤x) (hr : x≤r) (v : ℝ) :
    min (v*l) (v*r)≤v*x ∧ v*x≤max (v*l) (v*r) := by
  rcases le_total 0 v with h|h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h),
      (mul_le_mul_of_nonneg_left hr h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hr h),
      (mul_le_mul_of_nonpos_left hl h).trans (le_max_left _ _)⟩
theorem mul_ok {a b : QInterval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (mul a b) (x*y) := by
  unfold Holds mul
  push_cast
  have H := factor_bounds ha.1 ha.2 y
  have L := factor_bounds hb.1 hb.2 (a.lo:ℝ)
  have R := factor_bounds hb.1 hb.2 (a.hi:ℝ)
  rw [mul_comm y (a.lo:ℝ),mul_comm y (a.hi:ℝ),mul_comm y x] at H
  exact ⟨(le_min ((min_le_left _ _).trans L.1) ((min_le_right _ _).trans R.1)).trans H.1,
    H.2.trans (max_le (L.2.trans (le_max_left _ _)) (R.2.trans (le_max_right _ _)))⟩
theorem inv_ok {a : QInterval} {x : ℝ} (ha : Holds a x) (hp : 0<a.lo) :
    Holds (inv a) (1/x) := by
  unfold Holds inv
  push_cast
  have H : 0<(a.lo:ℝ) := Rat.cast_pos.mpr hp
  exact ⟨one_div_le_one_div_of_le (H.trans_le ha.1) ha.2,one_div_le_one_div_of_le H ha.1⟩
theorem div_ok {a b : QInterval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) (hp : 0<b.lo) :
    Holds (div a b) (x/y) := by
  have H := mul_ok ha (inv_ok hb hp)
  simpa [div,div_eq_mul_inv] using H
theorem log_ok {a : QInterval} {x : ℝ} (ha : Holds a x) (hp : 0<a.lo) (hP : 0<a.hi)
    (hl : 1≤FranklV22ShiftRatLog.normalized a.lo) (hr : 1≤FranklV22ShiftRatLog.normalized a.hi) :
    Holds (logQ a) (log x) := by
  have H : 0<(a.lo:ℝ) := Rat.cast_pos.mpr hp
  have Hx := H.trans_le ha.1
  exact ⟨(FranklV22ShiftRatLog.directed_log _ hp hl).1.trans (Real.log_le_log H ha.1),
    (Real.log_le_log Hx ha.2).trans (FranklV22ShiftRatLog.directed_log _ hP hr).2⟩
end FranklV22YZIntervals
#print axioms FranklV22YZIntervals.mul_ok
#print axioms FranklV22YZIntervals.log_ok
