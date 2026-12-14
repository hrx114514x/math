import Suite.FranklS31IntervalWide

namespace FranklS31PreparedConstants
open FranklS31Directed

def isClosed : Expr → Bool
  | .rat _ => true
  | .coord _ => false
  | .add a b | .sub a b | .mul a b | .div a b | .meet a b | .join a b => isClosed a && isClosed b
  | .ln a | .sqrt a => isClosed a

theorem closed_interval_independent (e : Expr) (f g : ℕ→Box)
    (H : isClosed e=true) : e.intervalWide f=e.intervalWide g := by
  induction e with
  | rat => rfl
  | coord => simp [isClosed] at H
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb
  | meet a b ha hb | join a b ha hb =>
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
    simp only [Expr.intervalWide,ha A,hb B]
  | ln a ha | sqrt a ha =>
    simp only [Expr.intervalWide,ha H]

inductive Prepared where
  | ready (data : Bool×Box)
  | coord (i : ℕ)
  | add (a b : Prepared) | sub (a b : Prepared) | mul (a b : Prepared) | div (a b : Prepared)
  | meet (a b : Prepared) | join (a b : Prepared)
  | ln (a : Prepared) | sqrt (a : Prepared)

def Prepared.eval (g : ℕ→Box) : Prepared → Bool×Box
  | .ready R => R
  | .coord i => (true,g i)
  | .add a b =>
    let A := a.eval g; let B := b.eval g
    (A.1 && B.1,(A.2.add B.2).rnd)
  | .sub a b =>
    let A := a.eval g; let B := b.eval g
    (A.1 && B.1,(A.2.sub B.2).rnd)
  | .mul a b =>
    let A := a.eval g; let B := b.eval g
    (A.1 && B.1,(A.2.mul B.2).rnd)
  | .div a b =>
    let A := a.eval g; let B := b.eval g
    (A.1 && B.1 && decide (0<B.2.lo),(A.2.div B.2).rnd)
  | .meet a b =>
    let A := a.eval g; let B := b.eval g
    (A.1 && B.1,A.2.meet B.2)
  | .join a b =>
    let A := a.eval g; let B := b.eval g
    (A.1 && B.1,A.2.join B.2)
  | .ln a =>
    let A := a.eval g
    (A.1 && A.2.lnWideValid,A.2.lnWide.rnd)
  | .sqrt a =>
    let A := a.eval g
    (A.1 && decide (0≤A.2.lo) && decide (A.2.hi≤4),A.2.sqrt.rnd)

private def root (e : Expr) (p : Prepared) : Prepared :=
  if isClosed e then .ready (e.intervalWide (fun _=>Box.point 0)) else p

/-- Evaluate each constant subtree before any dyadic split. This is
an exact sharing transformation, not a change of interval arithmetic. -/
def prepare : Expr→Prepared
  | .rat q => .ready (true,Box.point q)
  | .coord i => .coord i
  | .add a b => root (.add a b) (.add (prepare a) (prepare b))
  | .sub a b => root (.sub a b) (.sub (prepare a) (prepare b))
  | .mul a b => root (.mul a b) (.mul (prepare a) (prepare b))
  | .div a b => root (.div a b) (.div (prepare a) (prepare b))
  | .meet a b => root (.meet a b) (.meet (prepare a) (prepare b))
  | .join a b => root (.join a b) (.join (prepare a) (prepare b))
  | .ln a => root (.ln a) (.ln (prepare a))
  | .sqrt a => root (.sqrt a) (.sqrt (prepare a))

theorem prepared_eval_exact (e : Expr) (g : ℕ→Box) :
    (prepare e).eval g=e.intervalWide g := by
  induction e with
  | rat => rfl
  | coord => rfl
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb
  | meet a b ha hb | join a b ha hb =>
    simp only [prepare,root]
    split
    · rename_i H
      exact closed_interval_independent _ _ _ H
    · simp only [Prepared.eval,Expr.intervalWide,ha,hb]
  | ln a ha | sqrt a ha =>
    simp only [prepare,root]
    split
    · rename_i H
      exact closed_interval_independent _ _ _ H
    · simp only [Prepared.eval,Expr.intervalWide,ha]

end FranklS31PreparedConstants
#print axioms FranklS31PreparedConstants.prepared_eval_exact
