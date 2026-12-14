import Suite.PPTPencilData
import Suite.PPTStateCertificate
import Suite.PPTProductKernel
import Mathlib.Logic.Equiv.Fin.Basic

open scoped Matrix BigOperators

namespace PPTPencilKernel

abbrev IP := List ℤ

def eval {R : Type*} [CommRing R] (x : R) : IP → R
  | [] => 0
  | a::r => (a : R) + x * eval x r

def plus : IP → IP → IP
  | [], b => b
  | a, [] => a
  | x::xs, y::ys => (x+y)::plus xs ys

def scale (c : ℤ) (p : IP) : IP := p.map (c*·)

def times : IP → IP → IP
  | [], _ => []
  | a::r, p => plus (scale a p) (0::times r p)

def canon : IP → IP
  | [] => []
  | a::r => let s := canon r; if s=[] ∧ a=0 then [] else a::s

def addAll : List IP → IP
  | [] => []
  | a::p => plus a (addAll p)

theorem eval_plus {R : Type*} [CommRing R] (x : R) (p q : IP) :
    eval x (plus p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q =>
      simp only [plus,eval,Int.cast_add,ih]; ring

theorem eval_scale {R : Type*} [CommRing R] (x : R) (c : ℤ) (p : IP) :
    eval x (scale c p) = (c : R)*eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih =>
    simp only [scale,List.map_cons,eval,Int.cast_mul] at *
    rw [ih]; ring

theorem eval_times {R : Type*} [CommRing R] (x : R) (p q : IP) :
    eval x (times p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih =>
    simp only [times,eval_plus,eval_scale,eval,Int.cast_zero,zero_add,ih]
    ring

theorem eval_canon {R : Type*} [CommRing R] (x : R) (p : IP) :
    eval x (canon p) = eval x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [canon,eval]
    split
    · next h =>
      rw [h.1,eval] at ih
      rw [h.2, ← ih]
      simp [eval]
    · rw [eval,ih]

theorem eval_addAll {R : Type*} [CommRing R] (x : R) (p : List IP) :
    eval x (addAll p) = (p.map (eval x)).sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [addAll,eval_plus,ih]

open PPTPencilData PPTStateCertificate
abbrev A := Fin 6
abbrev B := Fin 10

def bp : A × B ≃ I := finProdFinEquiv

def leftPoly (i : A) : IP := left[i.val]?.getD []
def rightPoly (j : B) : IP := right[j.val]?.getD []
def direction (k : I) : IP := times (leftPoly (bp.symm k).1) (rightPoly (bp.symm k).2)

def rowPoly (i : I) : IP := addAll (List.ofFn fun j : I => scale (stateQ i j).num (direction j))

private theorem division_cert :
    ∀ i : I, canon (rowPoly i) = canon (times p (quotients[i.val]?.getD [])) := by
  native_decide

private theorem state_integer :
    ∀ i j : I, (↑(stateQ i j).num : ℚ) = stateQ i j := by native_decide

private theorem eval_rowPoly (x : ℂ) (i : I) :
    eval x (rowPoly i) = ∑ j : I, stateC i j * eval x (direction j) := by
  rw [rowPoly, eval_addAll, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply, eval_scale]
  congr 1
  change (↑(stateQ i j).num : ℂ) = cq (stateQ i j)
  exact (map_intCast cq (stateQ i j).num).symm.trans (congrArg cq (state_integer i j))

/-- All supplied matrix rows annihilate the tensor direction evaluated at
any complex root of the exact degree-15 integer polynomial. Only the
polynomial identities are checked here, not root spanning or reality. -/
theorem kills_root_direction (x : ℂ) (hx : eval x p = 0) :
    stateC.mulVec (fun k => eval x (direction k)) = 0 := by
  funext i
  change (∑ j : I, stateC i j * eval x (direction j)) = 0
  rw [← eval_rowPoly, ← eval_canon x (rowPoly i), division_cert i, eval_canon,
    eval_times, hx, zero_mul]

theorem direction_factor (x : ℂ) (i : A) (j : B) :
    eval x (direction (bp (i,j))) = (eval x (leftPoly i)) * (eval x (rightPoly j)) := by
  simp [direction, eval_times]

#print axioms kills_root_direction
#print axioms direction_factor

end PPTPencilKernel
