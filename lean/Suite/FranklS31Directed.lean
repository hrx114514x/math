import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklS31Directed
open Finset Real
structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr

def Box.Holds (a : Box) (x : ℝ) : Prop := (a.lo:ℝ)≤x ∧ x≤(a.hi:ℝ)
def Box.point (x : ℚ) : Box := ⟨x,x⟩
def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def Box.sub (a b : Box) : Box := a.add b.neg
def Box.mul (a b : Box) : Box := ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def Box.inv (a : Box) : Box := ⟨a.hi⁻¹,a.lo⁻¹⟩
def Box.div (a b : Box) : Box := a.mul b.inv
def Box.meet (a b : Box) : Box := ⟨min a.lo b.lo,min a.hi b.hi⟩
def Box.join (a b : Box) : Box := ⟨max a.lo b.lo,max a.hi b.hi⟩
def Box.sq (a : Box) : Box := a.mul a
def Box.clip (a : Box) : Box := (a.join (Box.point 0)).meet (Box.point 1)

theorem holds_point (x : ℚ) : (Box.point x).Holds x := ⟨le_rfl,le_rfl⟩
theorem holds_add {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.add b).Holds (x+y) := by
  unfold Box.Holds Box.add
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem holds_neg {a : Box} {x : ℝ} (hx : a.Holds x) : a.neg.Holds (-x) := by
  unfold Box.Holds Box.neg
  push_cast
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
theorem holds_sub {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.sub b).Holds (x-y) := by simpa only [Box.sub,sub_eq_add_neg] using holds_add hx (holds_neg hy)
theorem holds_min {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.meet b).Holds (min x y) := by
  unfold Box.Holds Box.meet
  push_cast
  exact ⟨min_le_min hx.1 hy.1,min_le_min hx.2 hy.2⟩
theorem holds_max {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.join b).Holds (max x y) := by
  unfold Box.Holds Box.join
  push_cast
  exact ⟨max_le_max hx.1 hy.1,max_le_max hx.2 hy.2⟩

private theorem mul_in_corners {a b c d x y : ℝ}
    (ax : a≤x) (xb : x≤b) (cy : c≤y) (yd : y≤d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d))≤x*y ∧
      x*y≤max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have h (e : ℝ) : min (e*c) (e*d)≤e*y ∧ e*y≤max (e*c) (e*d) := by
    by_cases he : 0≤e
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left cy he),
        (mul_le_mul_of_nonneg_left yd he).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left yd (le_of_not_ge he)),
        (mul_le_mul_of_nonpos_left cy (le_of_not_ge he)).trans (le_max_left _ _)⟩
  by_cases hy : 0≤y
  · exact ⟨(min_le_left _ _).trans ((h a).1.trans (mul_le_mul_of_nonneg_right ax hy)),
      (mul_le_mul_of_nonneg_right xb hy).trans ((h b).2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((h b).1.trans (mul_le_mul_of_nonpos_right xb (le_of_not_ge hy))),
      (mul_le_mul_of_nonpos_right ax (le_of_not_ge hy)).trans ((h a).2.trans (le_max_left _ _))⟩

theorem holds_mul {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  unfold Box.Holds Box.mul
  push_cast
  exact mul_in_corners hx.1 hx.2 hy.1 hy.2
theorem holds_sq {a : Box} {x : ℝ} (hx : a.Holds x) : a.sq.Holds (x^2) := by
  simpa only [Box.sq,pow_two] using holds_mul hx hx
theorem holds_inv {a : Box} {x : ℝ} (hx : a.Holds x) (hpos : 0<a.lo) :
    a.inv.Holds x⁻¹ := by
  have hl : (0:ℝ)<(a.lo:ℝ) := by exact_mod_cast hpos
  unfold Box.Holds Box.inv
  push_cast
  exact ⟨inv_anti₀ (hl.trans_le hx.1) hx.2,inv_anti₀ hl hx.1⟩
theorem holds_div {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) (hpos : 0<b.lo) :
    (a.div b).Holds (x/y) := by
  simpa only [Box.div,div_eq_mul_inv] using holds_mul hx (holds_inv hy hpos)

def Box.bisectSqrt (x lo hi : ℚ) : ℕ → Box
  | 0 => ⟨lo,hi⟩
  | n+1 =>
    let m := (lo+hi)/2
    if m*m≤x then bisectSqrt x m hi n else bisectSqrt x lo m n

theorem sqrt_bisect_sound (x lo hi : ℚ) (n : ℕ)
    (hn : 0≤lo) (hx : lo^2≤x) (hy : x≤hi^2) (hh : lo≤hi) :
    (Box.bisectSqrt x lo hi n).Holds (sqrt (x:ℝ)) := by
  induction n generalizing lo hi with
  | zero =>
    have hl : (0:ℝ)≤(lo:ℝ) := by exact_mod_cast hn
    have hh' : (lo:ℝ)≤(hi:ℝ) := by exact_mod_cast hh
    have hk : (lo:ℝ)^2≤(x:ℝ) := by exact_mod_cast hx
    have hj : (x:ℝ)≤(hi:ℝ)^2 := by exact_mod_cast hy
    exact ⟨(le_sqrt hl ((sq_nonneg _).trans hk)).mpr hk, (sqrt_le_iff.mpr ⟨hl.trans hh',hj⟩)⟩
  | succ n ih =>
    change (if ((lo+hi)/2)*((lo+hi)/2)≤x then Box.bisectSqrt x ((lo+hi)/2) hi n
      else Box.bisectSqrt x lo ((lo+hi)/2) n).Holds _
    split
    · rename_i hp
      exact ih _ _ (by linarith) (by simpa [pow_two] using hp) hy (by linarith)
    · rename_i hp
      exact ih _ _ hn hx (by simpa [pow_two] using (le_of_lt (lt_of_not_ge hp))) (by linarith)

def pow2 (k : ℕ) : ℚ := 2^k
def logIndex (x : ℚ) : ℕ :=
  ((List.range 14).find? fun k => decide (1/2≤x*pow2 k)).getD 14

def seriesQ (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => seriesQ z n + z^(n+1)/(n+1:ℕ)

theorem seriesQ_sum (z : ℚ) (n : ℕ) :
    seriesQ z n = ∑ i∈range n,z^(i+1)/((i:ℚ)+1) := by
  induction n with
  | zero => simp [seriesQ]
  | succ n ih => rw [seriesQ,ih,sum_range_succ]; push_cast; rfl

def scaledLog (x : ℚ) (k : ℕ) : Box :=
  let z := 1-x*pow2 k
  let s := seriesQ z 38
  ⟨-s-1/274877906944-(k:ℚ)*(6931471808/10000000000),
    -s+1/274877906944-(k:ℚ)*(6931471803/10000000000)⟩

theorem scaled_log_sound (x : ℚ) (k : ℕ)
    (hx : 1/2≤x*pow2 k) (hx' : x*pow2 k≤1) :
    (scaledLog x k).Holds (log (x:ℝ)) := by
  have h2 : (0:ℝ)<(pow2 k:ℝ) := by unfold pow2; push_cast; positivity
  have h₀ : (1/2:ℝ)≤(x:ℝ)*(pow2 k:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).2 hx
    push_cast at H
    exact H
  have h₁ : (x:ℝ)*(pow2 k:ℝ)≤1 := by exact_mod_cast hx'
  have xP : (0:ℝ)<(x:ℝ) := pos_of_mul_pos_left (by linarith only [h₀]) h2.le
  let z := 1-(x:ℝ)*(pow2 k:ℝ)
  have hz : 0≤z := by dsimp [z]; linarith only [h₁]
  have hz' : z≤1/2 := by dsimp [z]; linarith only [h₀]
  have H := abs_log_sub_add_sum_range_le (x:=z) (by rw [abs_of_nonneg hz]; exact hz'.trans_lt (by norm_num)) 38
  rw [abs_of_nonneg hz] at H
  have Hb : z^(38+1)/(1-z)≤(1/274877906944:ℝ) := by
    have HH := div_le_div_of_nonneg_left (pow_nonneg hz (38+1)) (by norm_num : (0:ℝ)<1/2)
      (by linarith only [hz'] : (1/2:ℝ)≤1-z)
    have HT := div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hz' (38+1)) (by norm_num : (0:ℝ)≤1/2)
    exact HH.trans (HT.trans (by norm_num))
  have E : log (1-z)=log (x:ℝ)+(k:ℝ)*log 2 := by
    rw [show 1-z=(x:ℝ)*(pow2 k:ℝ) by dsimp [z]; ring,log_mul xP.ne' h2.ne']
    unfold pow2
    push_cast
    rw [log_pow]
  have logLo : (6931471803/10000000000:ℝ)≤log 2 := by
    have h := log_two_gt_d9.le
    norm_num at h ⊢
    exact h
  have logHi : log 2≤(6931471808/10000000000:ℝ) := by
    have h := log_two_lt_d9.le
    norm_num at h ⊢
    exact h
  have lo := mul_le_mul_of_nonneg_left logLo (Nat.cast_nonneg k)
  have hi := mul_le_mul_of_nonneg_left logHi (Nat.cast_nonneg k)
  have T := abs_le.mp (H.trans Hb)
  rw [E] at T
  unfold scaledLog Box.Holds
  simp only
  simp only [seriesQ_sum]
  push_cast
  change -(∑ i∈range 38,z^(i+1)/((i:ℝ)+1))-1/274877906944-(k:ℝ)*(6931471808/10000000000)≤log (x:ℝ) ∧ _
  constructor
  · linarith only [T.1,hi]
  · change log (x:ℝ)≤ -(∑ i∈range 38,z^(i+1)/((i:ℝ)+1))+1/274877906944-(k:ℝ)*(6931471803/10000000000)
    linarith only [T.2,lo]

def Box.ln (a : Box) : Box := ⟨(scaledLog a.lo (logIndex a.lo)).lo,
    (scaledLog a.hi (logIndex a.hi)).hi⟩
def Box.lnValid (a : Box) : Bool :=
  decide (1/2≤a.lo*pow2 (logIndex a.lo) ∧ a.lo*pow2 (logIndex a.lo)≤1 ∧
          1/2≤a.hi*pow2 (logIndex a.hi) ∧ a.hi*pow2 (logIndex a.hi)≤1 ∧ 0<a.lo)

theorem holds_ln {a : Box} {x : ℝ} (hx : a.Holds x) (hv : a.lnValid = true) :
    a.ln.Holds (log x) := by
  have H := of_decide_eq_true hv
  have HP : (0:ℝ)<(a.lo:ℝ) := by exact_mod_cast H.2.2.2.2
  exact ⟨(scaled_log_sound a.lo _ H.1 H.2.1).1.trans (log_le_log HP hx.1),
    (log_le_log (HP.trans_le hx.1) hx.2).trans (scaled_log_sound a.hi _ H.2.2.1 H.2.2.2.1).2⟩

def Box.rnd (a : Box) : Box :=
  ⟨(⌊1000000000000*a.lo⌋:ℤ)/1000000000000,(⌈1000000000000*a.hi⌉:ℤ)/1000000000000⟩
theorem holds_rnd {a : Box} {x : ℝ} (hx : a.Holds x) : a.rnd.Holds x := by
  have L := (Rat.cast_le (K:=ℝ)).2 (Int.floor_le ((1000000000000:ℚ)*a.lo))
  have U := (Rat.cast_le (K:=ℝ)).2 (Int.le_ceil ((1000000000000:ℚ)*a.hi))
  push_cast at L U
  unfold Box.rnd Box.Holds
  push_cast
  constructor
  · exact (((div_le_iff₀ (by norm_num : (0:ℝ)<1000000000000)).2
      (L.trans_eq (mul_comm _ _))).trans hx.1)
  · refine hx.2.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<1000000000000)).2 ?_)
    rw [mul_comm]
    exact U

def Box.sqrt (a : Box) : Box :=
  ⟨(Box.bisectSqrt a.lo 0 2 42).lo,(Box.bisectSqrt a.hi 0 2 42).hi⟩
theorem holds_sqrt {a : Box} {x : ℝ} (hx : a.Holds x) (h0 : 0≤a.lo) (h4 : a.hi≤4) :
    a.sqrt.Holds (sqrt x) := by
  have H : a.lo≤a.hi := by exact_mod_cast hx.1.trans hx.2
  have lo := sqrt_bisect_sound a.lo 0 2 42 (by norm_num) (by simpa using h0)
    (by norm_num; exact H.trans h4) (by norm_num)
  have hi := sqrt_bisect_sound a.hi 0 2 42 (by norm_num) (by simpa using h0.trans H)
    (by norm_num; exact h4) (by norm_num)
  exact ⟨lo.1.trans (sqrt_le_sqrt hx.1),(sqrt_le_sqrt hx.2).trans hi.2⟩

inductive Expr
  | rat (r : ℚ) | coord (i : Nat)
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr) | div (a b : Expr)
  | meet (a b : Expr) | join (a b : Expr) | ln (a : Expr) | sqrt (a : Expr)
  deriving Inhabited

noncomputable def Expr.real (f : Nat→ℝ) : Expr→ℝ
  | .rat r => r | .coord i => f i
  | .add a b => a.real f+b.real f | .sub a b => a.real f-b.real f
  | .mul a b => a.real f*b.real f | .div a b => a.real f/b.real f
  | .meet a b => min (a.real f) (b.real f) | .join a b => max (a.real f) (b.real f)
  | .ln a => log (a.real f) | .sqrt a => Real.sqrt (a.real f)

def Expr.interval (g : Nat→Box) : Expr → Bool × Box
  | .rat r => (true,Box.point r) | .coord i => (true,g i)
  | .add a b => ((a.interval g).1 && (b.interval g).1,((a.interval g).2.add (b.interval g).2).rnd)
  | .sub a b => ((a.interval g).1 && (b.interval g).1,((a.interval g).2.sub (b.interval g).2).rnd)
  | .mul a b => ((a.interval g).1 && (b.interval g).1,((a.interval g).2.mul (b.interval g).2).rnd)
  | .div a b => ((a.interval g).1 && (b.interval g).1 && decide (0<(b.interval g).2.lo),
      ((a.interval g).2.div (b.interval g).2).rnd)
  | .meet a b => ((a.interval g).1 && (b.interval g).1,(a.interval g).2.meet (b.interval g).2)
  | .join a b => ((a.interval g).1 && (b.interval g).1,(a.interval g).2.join (b.interval g).2)
  | .ln a => ((a.interval g).1 && (a.interval g).2.lnValid,(a.interval g).2.ln.rnd)
  | .sqrt a => ((a.interval g).1 && decide (0≤(a.interval g).2.lo) && decide ((a.interval g).2.hi≤4),
      (a.interval g).2.sqrt.rnd)

theorem interval_sound (e : Expr) (f : Nat→ℝ) (g : Nat→Box) (hg : ∀ i,(g i).Holds (f i))
    (ok : (e.interval g).1 = true) :
    (e.interval g).2.Holds (e.real f) := by
  induction e with
  | rat r => exact holds_point _
  | coord i => exact hg _
  | add a b ha hb =>
    simp only [Expr.interval,Bool.and_eq_true] at ok
    exact holds_rnd (holds_add (ha ok.1) (hb ok.2))
  | sub a b ha hb =>
    simp only [Expr.interval,Bool.and_eq_true] at ok
    exact holds_rnd (holds_sub (ha ok.1) (hb ok.2))
  | mul a b ha hb =>
    simp only [Expr.interval,Bool.and_eq_true] at ok
    exact holds_rnd (holds_mul (ha ok.1) (hb ok.2))
  | div a b ha hb =>
    simp only [Expr.interval,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact holds_rnd (holds_div (ha ok.1.1) (hb ok.1.2) ok.2)
  | meet a b ha hb =>
    simp only [Expr.interval,Bool.and_eq_true] at ok
    exact holds_min (ha ok.1) (hb ok.2)
  | join a b ha hb =>
    simp only [Expr.interval,Bool.and_eq_true] at ok
    exact holds_max (ha ok.1) (hb ok.2)
  | ln a ha =>
    simp only [Expr.interval,Bool.and_eq_true] at ok
    exact holds_rnd (holds_ln (ha ok.1) ok.2)
  | sqrt a ha =>
    simp only [Expr.interval,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact holds_rnd (holds_sqrt (ha ok.1.1) ok.1.2 ok.2)


end FranklS31Directed
#print axioms FranklS31Directed.holds_mul
#print axioms FranklS31Directed.sqrt_bisect_sound

#print axioms FranklS31Directed.scaled_log_sound
#print axioms FranklS31Directed.holds_rnd
#print axioms FranklS31Directed.holds_sqrt

#print axioms FranklS31Directed.interval_sound
