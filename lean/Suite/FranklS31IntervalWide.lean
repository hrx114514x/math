import Suite.FranklS31IntervalFast

namespace FranklS31Directed
open Real

/-- Reuse the exact same certified centered log series. Only the bounded
    dyadic normalization search is widened to include small squared rates. -/
def logIndexWide (x : ℚ) : ℕ :=
  ((List.range 36).find? fun k => decide (1/2≤x*pow2 k)).getD 36

def Box.lnWide (a : Box) : Box := ⟨(scaledLog a.lo (logIndexWide a.lo)).lo,
    (scaledLog a.hi (logIndexWide a.hi)).hi⟩
def Box.lnWideValid (a : Box) : Bool :=
  decide (1/2≤a.lo*pow2 (logIndexWide a.lo) ∧ a.lo*pow2 (logIndexWide a.lo)≤1 ∧
          1/2≤a.hi*pow2 (logIndexWide a.hi) ∧ a.hi*pow2 (logIndexWide a.hi)≤1 ∧ 0<a.lo)

theorem holds_ln_wide {a : Box} {x : ℝ} (hx : a.Holds x) (hv : a.lnWideValid = true) :
    a.lnWide.Holds (log x) := by
  have H := of_decide_eq_true hv
  have HP : (0:ℝ)<(a.lo:ℝ) := by exact_mod_cast H.2.2.2.2
  exact ⟨(scaled_log_sound a.lo _ H.1 H.2.1).1.trans (log_le_log HP hx.1),
    (log_le_log (HP.trans_le hx.1) hx.2).trans (scaled_log_sound a.hi _ H.2.2.1 H.2.2.2.1).2⟩

def Expr.intervalWide (g : Nat→Box) : Expr → Bool × Box
  | .rat r => (true,Box.point r)
  | .coord i => (true,g i)
  | .add a b =>
    let A := a.intervalWide g; let B := b.intervalWide g
    (A.1 && B.1,(A.2.add B.2).rnd)
  | .sub a b =>
    let A := a.intervalWide g; let B := b.intervalWide g
    (A.1 && B.1,(A.2.sub B.2).rnd)
  | .mul a b =>
    let A := a.intervalWide g; let B := b.intervalWide g
    (A.1 && B.1,(A.2.mul B.2).rnd)
  | .div a b =>
    let A := a.intervalWide g; let B := b.intervalWide g
    (A.1 && B.1 && decide (0<B.2.lo),(A.2.div B.2).rnd)
  | .meet a b =>
    let A := a.intervalWide g; let B := b.intervalWide g
    (A.1 && B.1,A.2.meet B.2)
  | .join a b =>
    let A := a.intervalWide g; let B := b.intervalWide g
    (A.1 && B.1,A.2.join B.2)
  | .ln a =>
    let A := a.intervalWide g
    (A.1 && A.2.lnWideValid,A.2.lnWide.rnd)
  | .sqrt a =>
    let A := a.intervalWide g
    (A.1 && decide (0≤A.2.lo) && decide (A.2.hi≤4),A.2.sqrt.rnd)

theorem interval_wide_sound (e : Expr) (f : Nat→ℝ) (g : Nat→Box) (hg : ∀ i,(g i).Holds (f i))
    (ok : (e.intervalWide g).1 = true) :
    (e.intervalWide g).2.Holds (e.real f) := by
  induction e with
  | rat r => exact holds_point _
  | coord i => exact hg _
  | add a b ha hb =>
    simp only [Expr.intervalWide,Bool.and_eq_true] at ok
    exact holds_rnd (holds_add (ha ok.1) (hb ok.2))
  | sub a b ha hb =>
    simp only [Expr.intervalWide,Bool.and_eq_true] at ok
    exact holds_rnd (holds_sub (ha ok.1) (hb ok.2))
  | mul a b ha hb =>
    simp only [Expr.intervalWide,Bool.and_eq_true] at ok
    exact holds_rnd (holds_mul (ha ok.1) (hb ok.2))
  | div a b ha hb =>
    simp only [Expr.intervalWide,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact holds_rnd (holds_div (ha ok.1.1) (hb ok.1.2) ok.2)
  | meet a b ha hb =>
    simp only [Expr.intervalWide,Bool.and_eq_true] at ok
    exact holds_min (ha ok.1) (hb ok.2)
  | join a b ha hb =>
    simp only [Expr.intervalWide,Bool.and_eq_true] at ok
    exact holds_max (ha ok.1) (hb ok.2)
  | ln a ha =>
    simp only [Expr.intervalWide,Bool.and_eq_true] at ok
    exact holds_rnd (holds_ln_wide (ha ok.1) ok.2)
  | sqrt a ha =>
    simp only [Expr.intervalWide,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact holds_rnd (holds_sqrt (ha ok.1.1) ok.1.2 ok.2)


end FranklS31Directed
#print axioms FranklS31Directed.interval_wide_sound
