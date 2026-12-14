import Suite.FranklS31Directed

namespace FranklS31Directed

/-- The same arithmetic, but preserve a single recursive calculation
per child in the native evaluator even when both its guard and its box
are used. -/
def Expr.intervalFast (g : Nat→Box) : Expr → Bool × Box
  | .rat r => (true,Box.point r)
  | .coord i => (true,g i)
  | .add a b =>
    let A := a.intervalFast g; let B := b.intervalFast g
    (A.1 && B.1,(A.2.add B.2).rnd)
  | .sub a b =>
    let A := a.intervalFast g; let B := b.intervalFast g
    (A.1 && B.1,(A.2.sub B.2).rnd)
  | .mul a b =>
    let A := a.intervalFast g; let B := b.intervalFast g
    (A.1 && B.1,(A.2.mul B.2).rnd)
  | .div a b =>
    let A := a.intervalFast g; let B := b.intervalFast g
    (A.1 && B.1 && decide (0<B.2.lo),(A.2.div B.2).rnd)
  | .meet a b =>
    let A := a.intervalFast g; let B := b.intervalFast g
    (A.1 && B.1,A.2.meet B.2)
  | .join a b =>
    let A := a.intervalFast g; let B := b.intervalFast g
    (A.1 && B.1,A.2.join B.2)
  | .ln a =>
    let A := a.intervalFast g
    (A.1 && A.2.lnValid,A.2.ln.rnd)
  | .sqrt a =>
    let A := a.intervalFast g
    (A.1 && decide (0≤A.2.lo) && decide (A.2.hi≤4),A.2.sqrt.rnd)

theorem intervalFast_correct (e : Expr) (g : Nat→Box) :
    e.intervalFast g=e.interval g := by
  induction e <;> simp_all only [Expr.intervalFast,Expr.interval]

theorem intervalFast_sound (e : Expr) (f : Nat→ℝ) (g : Nat→Box)
    (hg : ∀ i,(g i).Holds (f i)) (ok : (e.intervalFast g).1=true) :
    (e.intervalFast g).2.Holds (e.real f) := by
  rw [intervalFast_correct] at ok ⊢
  exact interval_sound e f g hg ok

end FranklS31Directed
#print axioms FranklS31Directed.intervalFast_correct
#print axioms FranklS31Directed.intervalFast_sound
