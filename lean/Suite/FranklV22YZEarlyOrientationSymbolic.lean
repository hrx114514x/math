import Suite.FranklV22YZEarlyOrientationTile

namespace FranklV22YZEarlyOrientationSymbolic
open FranklV22YZEarlyOrientationTile
open FranklV22ShiftEntropyConcave (h)
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

deriving instance DecidableEq for Op

inductive E
  | q | m | c (k : ℚ) | app (o : Op) (a b : E)
  deriving DecidableEq

private def lookup {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a::_, 0 => a
  | _::as, n+1 => lookup d as n

noncomputable def operation (o : Op) (a b : ℝ) : ℝ :=
  match o with
  | .add => a+b | .sub => a-b | .mul => a*b | .div => a/b
  | .log => Real.log a | .ent => h a | .min => min a b | .max => max a b

noncomputable def eval (q m : ℝ) : E→ℝ
  | .q => q | .m => m | .c k => (k:ℝ)
  | .app o a b => operation o (eval q m a) (eval q m b)

private def step (xs : List E) : Instr→E
  | .q => .q | .m => .m | .const c => .c c
  | .apply op i j => .app op (lookup (.c 0) xs i) (lookup (.c 0) xs j)

def run : List Instr→List E→List E
  | [], xs => xs
  | i::is, xs => run is (step xs i :: xs)

private theorem eval_lookup (q m : ℝ) (xs : List E) (i : ℕ) :
    eval q m (lookup (.c 0) xs i) = lookup 0 (xs.map (eval q m)) i := by
  induction xs generalizing i with
  | nil => norm_num [lookup,eval]
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

open Lean Meta in
elab "tile_lookup%" : term =>
  mkConstWithFreshMVarLevels (Name.str (Name.str (Name.num `_private.Suite.FranklV22YZEarlyOrientationTile 0)
    "FranklV22YZEarlyOrientationTile") "getOr")

private theorem lookup_eq {α : Type*} (d : α) (xs : List α) (i : ℕ) :
    lookup d xs i = tile_lookup% d xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem run_symbol_sound (q m : ℝ) (is : List Instr) (xs : List E) :
    (run is xs).map (eval q m) = runR q m is (xs.map (eval q m)) := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [run,ih,List.map_cons,runR]
    congr 1
    apply congrArg (fun a=>a::xs.map (eval q m))
    cases i with
    | q => rfl
    | m => rfl
    | const c => rfl
    | apply op i j =>
      change operation op (eval q m (lookup (.c 0) xs i)) (eval q m (lookup (.c 0) xs j)) = _
      rw [eval_lookup,eval_lookup,lookup_eq,lookup_eq]
      cases op <;> rfl

def symbolicOutputs : E×E×E×E×E×E×E :=
  let z := run originalOrientationInstructions []
  ⟨lookup (.c 0) z 1,lookup (.c 0) z 0,lookup (.c 0) z 99,lookup (.c 0) z 82,
   lookup (.c 0) z 260,lookup (.c 0) z 364,lookup (.c 0) z 158⟩

theorem recordOutputs_read_symbolic (q m : ℝ) :
    let Z := symbolicOutputs
    recordOutputs q m =
      ⟨eval q m Z.1,eval q m Z.2.1,eval q m Z.2.2.1,eval q m Z.2.2.2.1,
        eval q m Z.2.2.2.2.1,eval q m Z.2.2.2.2.2.1,eval q m Z.2.2.2.2.2.2⟩ := by
  let z := run originalOrientationInstructions []
  let f := eval q m
  have Z : z.map f = runR q m originalOrientationInstructions [] := run_symbol_sound q m _ []
  unfold recordOutputs symbolicOutputs
  rw [← Z]
  simp only [←lookup_eq, f, z, eval_lookup]

end FranklV22YZEarlyOrientationSymbolic
#print axioms FranklV22YZEarlyOrientationSymbolic.recordOutputs_read_symbolic
