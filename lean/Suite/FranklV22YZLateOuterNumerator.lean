import Suite.FranklV22YZEarlyActualJetProgram
import Suite.FranklV22YZEarlyRawTransfer

namespace FranklV22YZLateOuterNumerator
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet FranklV22YZEarlyActualJetProgram
open FranklV22YZEarlyOrientationTile (Op)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer

inductive Expr
  | mean
  | c (q : ℚ)
  | op (o : Op) (x y : Expr)
  | sq (x : Expr)

def ab (x y : Expr) := Expr.op .add x y
def sb (x y : Expr) := Expr.op .sub x y
def mb (x y : Expr) := Expr.op .mul x y
def db (x y : Expr) := Expr.op .div x y
def lb (x : Expr) := Expr.op .log x (.c 0)
def hb (x : Expr) := Expr.op .ent x (.c 0)
local infixl:65 " +. " => ab
local infixl:65 " -. " => sb
local infixl:70 " *. " => mb
local infixl:70 " /. " => db

noncomputable def realE (m : ℝ) : Expr→ℝ
  | .mean => m
  | .c q => (q:ℝ)
  | .op o x y => opR o (realE m x) (realE m y)
  | .sq x => (realE m x)^2

def jetE (m : Jet) : Expr→Option Jet
  | .mean => some m
  | .c q => some (constJ q)
  | .op o x y => do
    let X ← jetE m x
    let Y ← jetE m y
    opJ o X Y
  | .sq x => (jetE m x).map sqJ

theorem jetE_sound {m : Jet} {f : ℝ→ℝ} {u : ℝ} (M : Sem m f u)
    (e : Expr) {j : Jet} (H : jetE m e=some j) :
    Sem j (fun t=>realE (f t) e) u := by
  induction e generalizing j with
  | mean => exact (Option.some.inj H) ▸ M
  | c q => exact (Option.some.inj H) ▸ const_ok q u
  | op o x y ihx ihy =>
    simp only [jetE] at H
    cases X : jetE m x with
    | none => simp [X] at H
    | some a =>
      cases Y : jetE m y with
      | none => simp [X,Y] at H
      | some b =>
        simp only [X,Y,Option.bind_some] at H
        exact op_ok o (ihx X) (ihy Y) H
  | sq x ih =>
    simp only [jetE] at H
    cases X : jetE m x with
    | none => simp [X] at H
    | some a =>
      have H' : sqJ a=j := Option.some.inj (by simpa only [X,Option.map_some] using H)
      exact H' ▸ sqJ_ok (ih X)

def c (q : ℚ) := Expr.c q
def S : Expr := c 0.61120
def T : Expr := c 9.55
def G : Expr := c 2 *. S -. c 1
def Θ : Expr := (c 0.5 -. .sq S) /. (S -. .sq S) -. c 0.014
def ν : Expr := (c 0.03 *. c (1/4) +. c 0.97 *. c (1/8)) *. (c 1 +. G) /. G -. c 1
def mix (a b : Expr) := c 0.03 *. a +. c 0.97 *. b
def A : Expr := mix (hb (c (1/4))) (hb (c (1/8)))  /.  lb (c 2)
def d0 : Expr := hb (.sq S) -. hb S
def rankE (m : Expr) : Expr :=
  hb (Θ *. m +. (c 1 -. Θ) *. .sq m) -. Θ *. hb m -. (c 1 -. Θ) *. hb (.sq m)
def pool (a : ℚ) (m : Expr) : Expr := .sq m +. c (2*a) *. m *. (c 1 -. m)
def fE (a : ℚ) (m : Expr) := hb (pool a m) -. hb m
def xiE (a : ℚ) (m : Expr) : Expr :=
  (c 1 +. (c 0 -. lb (c (2*a) +. c (1-2*a) *. m)) /. (c 0 -. lb m)) /. c 2
def κ (m : Expr) : Expr := A -. mix (xiE (1/4) m) (xiE (1/8) m)
def β : Expr := c 1 +. G -. (c 2 *. A -. c 1 -. ν) /. T
def offsetE (allowance : ℚ) (m : Expr) :=
  (c 1 +. G) *. d0 -. c allowance /. T +. 
    ((c 2 *. A -. c 1) *. hb m +. ν *. d0 -. κ m *. hb (.sq m) +. 
      mix (fE (1/4) S -. fE (1/4) m) (fE (1/8) S -. fE (1/8) m)) /. T
     -. G *. (rankE m -. rankE S)

noncomputable def offset (allowance : ℚ) (m : ℝ) := realE m (offsetE allowance .mean)
noncomputable def beta : ℝ := realE 0 β
noncomputable def normalizedTail (allowance : ℚ) (q m : ℝ) :=
  -beta*A0 q/m-offset allowance m/m^2

theorem normalized_tail_derivative {m d : ℝ} (allowance : ℚ) (q : ℝ) (M : 0<m)
    (H : HasDerivAt (offset allowance) d m) :
    HasDerivAt (normalizedTail allowance q)
      ((beta*m*A0 q+2*offset allowance m-m*d)/m^3) m := by
  have E := (((hasDerivAt_const m (-beta*A0 q)).div (hasDerivAt_id m) M.ne').sub
    (H.div ((hasDerivAt_id m).pow 2) (pow_ne_zero _ M.ne')))
  convert E using 1
  field_simp [M.ne']
  ring

end FranklV22YZLateOuterNumerator
#print axioms FranklV22YZLateOuterNumerator.jetE_sound
#print axioms FranklV22YZLateOuterNumerator.normalized_tail_derivative
