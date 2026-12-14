import Suite.FranklV22YZEarlyActualCenter

namespace FranklV22YZEarlyActualJetProgram
open FranklV22YZIntervals FranklV22YZEarlyActualJet FranklV22YZEarlyActualCenter
open FranklV22YZEarlyOrientationTile FranklV22ShiftRatEntropy FranklV22ShiftEntropyConcave
set_option maxHeartbeats 900000

inductive Cmd
  | base (i : Instr)
  | square (i : ℕ)

def opJ (o : Op) (A B : Jet) : Option Jet :=
  match o with
  | .add => some (addJ A B)
  | .sub => some (subJ A B)
  | .mul => some (mulJ A B)
  | .div => if 0<B.val.lo then some (divJ A B) else none
  | .log => if validLog A.val.lo ∧ validLog A.val.hi then some (logJ A) else none
  | .ent => if 0<A.val.lo ∧ A.val.hi<1 ∧ valid A.val.lo ∧ valid A.val.hi ∧
      validLog (oddsI A.val).lo ∧ validLog (oddsI A.val).hi then some (entJ A) else none
  | .max | .min => none

noncomputable def opR (o : Op) (x y : ℝ) : ℝ :=
  match o with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .log => Real.log x
  | .ent => h x
  | .max => max x y
  | .min => min x y

theorem op_ok (o : Op) {A B C : Jet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Sem A f x) (hg : Sem B g x) (H : opJ o A B = some C) :
    Sem C (fun t => opR o (f t) (g t)) x := by
  cases o
  · exact (Option.some.inj H) ▸ addJ_ok hf hg
  · exact (Option.some.inj H) ▸ subJ_ok hf hg
  · exact (Option.some.inj H) ▸ mulJ_ok hf hg
  · simp only [opJ] at H
    split at H
    next ht => exact (Option.some.inj H) ▸ divJ_ok hf hg ht
    next => contradiction
  · simp only [opJ] at H
    split at H
    next ht => exact (Option.some.inj H) ▸ logJ_ok hf ht.1 ht.2
    next => contradiction
  · simp only [opJ] at H
    split at H
    next ht =>
      exact (Option.some.inj H) ▸ entJ_ok hf ht.1 ht.2.1 ht.2.2.1
        ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
    next => contradiction
  · simp [opJ] at H
  · simp [opJ] at H

def constJ (k : ℚ) : Jet := ⟨encloseConst k, point 0⟩

theorem const_ok (k : ℚ) (x : ℝ) : Sem (constJ k) (fun _ => (k:ℝ)) x := by
  exact ⟨encloseConst_ok k,0,(by simpa using (point_ok (0:ℚ))),hasDerivAt_const x (k:ℝ)⟩

def getOr {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a::_, 0 => a
  | _::as, i+1 => getOr d as i

theorem get_ok {xs : List Jet} {ys : List (ℝ → ℝ)} {x : ℝ}
    (H : List.Forall₂ (fun a f => Sem a f x) xs ys) (i : ℕ) :
    Sem (getOr (constJ 0) xs i) (getOr (fun _ => 0) ys i) x := by
  induction H generalizing i with
  | nil => simpa [getOr] using const_ok 0 x
  | cons H _ ih =>
    cases i with
    | zero => exact H
    | succ j => exact ih j

noncomputable def stepR (f g : ℝ → ℝ) (xs : List (ℝ → ℝ)) : Cmd → (ℝ → ℝ)
  | .base .q => f
  | .base .m => g
  | .base (.const k) => fun _ => (k:ℝ)
  | .base (.apply o i j) => fun t => opR o (getOr (fun _ => 0) xs i t) (getOr (fun _ => 0) xs j t)
  | .square i => fun t => (getOr (fun _ => 0) xs i t)^2

def stepJ (Q M : Jet) (xs : List Jet) : Cmd → Option Jet
  | .base .q => some Q
  | .base .m => some M
  | .base (.const k) => some (constJ k)
  | .base (.apply o i j) => opJ o (getOr (constJ 0) xs i) (getOr (constJ 0) xs j)
  | .square i => some (sqJ (getOr (constJ 0) xs i))

theorem step_ok {Q M : Jet} {f g : ℝ → ℝ} {x : ℝ}
    (hq : Sem Q f x) (hm : Sem M g x)
    {xs : List Jet} {ys : List (ℝ → ℝ)}
    (hs : List.Forall₂ (fun a k => Sem a k x) xs ys)
    (cmd : Cmd) {S : Jet} (H : stepJ Q M xs cmd = some S) :
    Sem S (stepR f g ys cmd) x := by
  cases cmd with
  | base i =>
    cases i with
    | q => exact (Option.some.inj H) ▸ hq
    | m => exact (Option.some.inj H) ▸ hm
    | const k => exact (Option.some.inj H) ▸ const_ok k x
    | apply o i j => exact op_ok o (get_ok hs i) (get_ok hs j) H
  | square j => exact (Option.some.inj H) ▸ sqJ_ok (get_ok hs j)

def runJ (Q M : Jet) : List Cmd → List Jet → Option (List Jet)
  | [], xs => some xs
  | i::is, xs => (stepJ Q M xs i).bind (fun a => runJ Q M is (a::xs))

noncomputable def runR (f g : ℝ → ℝ) : List Cmd → List (ℝ → ℝ) → List (ℝ → ℝ)
  | [], ys => ys
  | i::is, ys => runR f g is (stepR f g ys i :: ys)

theorem run_ok (code : List Cmd) {Q M : Jet} {f g : ℝ → ℝ} {x : ℝ}
    (hq : Sem Q f x) (hm : Sem M g x)
    {xs ys : List Jet} {fs : List (ℝ → ℝ)}
    (hs : List.Forall₂ (fun a k => Sem a k x) xs fs)
    (H : runJ Q M code xs = some ys) :
    List.Forall₂ (fun a k => Sem a k x) ys (runR f g code fs) := by
  induction code generalizing xs fs with
  | nil =>
    have E : xs = ys := Option.some.inj H
    exact E ▸ hs
  | cons i is ih =>
    change (stepJ Q M xs i).bind (fun a => runJ Q M is (a::xs)) = some ys at H
    cases hb : stepJ Q M xs i with
    | none => simp [hb] at H
    | some a =>
      rw [hb] at H
      exact ih (List.Forall₂.cons (step_ok hq hm hs i hb) hs) H

end FranklV22YZEarlyActualJetProgram
#print axioms FranklV22YZEarlyActualJetProgram.run_ok
