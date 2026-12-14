import Suite.PPTProductZerosAppendixKrylovExactPoly
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 600000
set_option maxRecDepth 2500

section Reflection
variable {R : Type} [CommRing R]

noncomputable def appendixListPoly : List R → R[X]
  | [] => 0
  | a::l => C a + X * appendixListPoly l

def appendixListAdd : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a::l, b::m => (a+b)::appendixListAdd l m

def appendixListMul : List R → List R → List R
  | [], _ => []
  | a::l, m => appendixListAdd (m.map (a * ·)) (0 :: appendixListMul l m)

theorem appendix_list_add_sound (a b : List R) :
    appendixListPoly (appendixListAdd a b) = appendixListPoly a + appendixListPoly b := by
  induction a generalizing b with
  | nil => simp [appendixListAdd,appendixListPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [appendixListAdd,appendixListPoly]
    | cons y ys =>
      simp only [appendixListAdd,appendixListPoly, map_add,ih]
      ring

theorem appendix_list_scale_sound (a : R) (b : List R) :
    appendixListPoly (b.map (a * ·)) = C a * appendixListPoly b := by
  induction b with
  | nil => simp [appendixListPoly]
  | cons x xs ih =>
    simp only [List.map_cons,appendixListPoly,map_mul,ih]
    ring

theorem appendix_list_mul_sound (a b : List R) :
    appendixListPoly (appendixListMul a b) = appendixListPoly a * appendixListPoly b := by
  induction a with
  | nil => simp [appendixListPoly,appendixListMul]
  | cons x xs ih =>
    simp only [appendixListMul,appendix_list_add_sound,appendix_list_scale_sound,appendixListPoly,
      map_zero,zero_add,ih]
    ring

def appendixListIdx (n : ℕ) : List R → List R
  | [] => []
  | a::l => ((n:R)*a) :: appendixListIdx (n+1) l

private theorem appendix_list_idx_sound (n : ℕ) (l : List R) :
    appendixListPoly (appendixListIdx n l) =
      C (n:R)*appendixListPoly l + X*(appendixListPoly l).derivative := by
  induction l generalizing n with
  | nil => simp [appendixListIdx,appendixListPoly]
  | cons a l ih =>
    simp only [appendixListIdx,appendixListPoly,map_mul,ih,derivative_add,derivative_C,
      zero_add,derivative_mul,derivative_X,one_mul,Nat.cast_add,Nat.cast_one,map_add,map_one]
    ring

def appendixListDiff (l : List R) : List R := appendixListIdx 1 l.tail

theorem appendix_list_diff_sound (l : List R) :
    appendixListPoly (appendixListDiff l) = (appendixListPoly l).derivative := by
  cases l with
  | nil => simp [appendixListDiff,appendixListIdx,appendixListPoly]
  | cons a l =>
    simp [appendixListDiff,appendixListPoly,appendix_list_idx_sound,derivative_mul]

theorem appendix_list_poly_of_zero_tail (n : ℕ) :
    appendixListPoly (List.replicate n (0:R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,appendixListPoly,ih]

theorem appendix_list_poly_one_zero_tail (n : ℕ) :
    appendixListPoly (1 :: List.replicate n (0:R)) = 1 := by
  simp [appendixListPoly,appendix_list_poly_of_zero_tail]
end Reflection

abbrev pencilAppendixModCoefficients (q : ℕ) :=
  pencilAppendixCoefficients.map (fun i : ℤ => (i : ZMod q))

noncomputable def pencilAppendixModPoly (q : ℕ) : (ZMod q)[X] :=
  pencilAppendixPoly.map (Int.castRingHom (ZMod q))

private theorem appendix_poly_map_list (q : ℕ) (l : List ℤ) :
    (pencilAppendixEval (X : ℤ[X]) l).map (Int.castRingHom (ZMod q)) =
      appendixListPoly (l.map (fun i : ℤ => (i : ZMod q))) := by
  induction l with
  | nil => simp [pencilAppendixEval,appendixListPoly]
  | cons a l ih =>
    simp only [pencilAppendixEval, List.map_cons, appendixListPoly,Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, ih]
    congr 1
    change (Polynomial.mapRingHom (Int.castRingHom (ZMod q))) (a:ℤ[X]) = _
    rw [map_intCast]
    exact (map_intCast (C : ZMod q →+* (ZMod q)[X]) a).symm

theorem pencil_appendix_mod_poly_literal (q : ℕ) :
    pencilAppendixModPoly q = appendixListPoly (pencilAppendixModCoefficients q) :=
  appendix_poly_map_list q _

theorem appendix_squarefree_certificate {q : ℕ} [Fact q.Prime]
    (u v : List (ZMod q)) (n : ℕ)
    (h : appendixListAdd (appendixListMul u (pencilAppendixModCoefficients q))
      (appendixListMul v (appendixListDiff (pencilAppendixModCoefficients q))) =
      1 :: List.replicate n 0) :
    IsCoprime (pencilAppendixModPoly q) (pencilAppendixModPoly q).derivative := by
  refine ⟨appendixListPoly u,appendixListPoly v,?_⟩
  simpa only [appendix_list_add_sound,appendix_list_mul_sound,appendix_list_diff_sound,
    ← pencil_appendix_mod_poly_literal,appendix_list_poly_one_zero_tail] using congrArg appendixListPoly h

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem pencil_appendix_mod_31_squarefree_cert :
    IsCoprime (pencilAppendixModPoly 31) (pencilAppendixModPoly 31).derivative :=
  appendix_squarefree_certificate
    [4,5,14,25,28,6,5,4,9,17,2,10,20,17]
    [15,21,20,26,4,9,9,16,13,22,24,11,12,9,3] 28 (by native_decide)

theorem pencil_appendix_mod_61_squarefree_cert :
    IsCoprime (pencilAppendixModPoly 61) (pencilAppendixModPoly 61).derivative :=
  appendix_squarefree_certificate
    [34,40,27,33,1,58,53,28,7,2,15,11,53,12]
    [45,56,31,42,25,29,26,3,59,33,37,4,22,2,48] 28 (by native_decide)

theorem pencil_appendix_mod_11_squarefree_cert :
    IsCoprime (pencilAppendixModPoly 11) (pencilAppendixModPoly 11).derivative :=
  appendix_squarefree_certificate
    [0,2,3,8,3,10,4,2,3,10,5,9,8,1]
    [4,10,6,4,5,9,3,6,9,5,0,7,5,7,8] 28 (by native_decide)

noncomputable def pencilAppendixFactor61Small : (ZMod 61)[X] := appendixListPoly [60,1]
noncomputable def pencilAppendixFactor61Large : (ZMod 61)[X] :=
  appendixListPoly [12,49,27,33,1,43,55,46,0,42,30,25,5,4,1]
noncomputable def pencilAppendixFactor11Small : (ZMod 11)[X] := appendixListPoly [1,1,1]
noncomputable def pencilAppendixFactor11Large : (ZMod 11)[X] :=
  appendixListPoly [10,4,10,2,7,10,1,6,10,8,0,1,9,1]

theorem pencil_appendix_mod_61_exact_factorization :
    pencilAppendixModPoly 61 = pencilAppendixFactor61Small * pencilAppendixFactor61Large := by
  rw [pencil_appendix_mod_poly_literal, pencilAppendixFactor61Small, pencilAppendixFactor61Large,
    ← appendix_list_mul_sound]
  exact congrArg appendixListPoly (by native_decide)

theorem pencil_appendix_mod_11_exact_factorization :
    pencilAppendixModPoly 11 = pencilAppendixFactor11Small * pencilAppendixFactor11Large := by
  rw [pencil_appendix_mod_poly_literal, pencilAppendixFactor11Small, pencilAppendixFactor11Large,
    ← appendix_list_mul_sound]
  exact congrArg appendixListPoly (by native_decide)

#print axioms pencil_appendix_mod_61_exact_factorization
#print axioms pencil_appendix_mod_11_exact_factorization
#print axioms pencil_appendix_mod_31_squarefree_cert
#print axioms pencil_appendix_mod_61_squarefree_cert
#print axioms pencil_appendix_mod_11_squarefree_cert
end LeanSuite.PPTSlot

