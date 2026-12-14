import Suite.PPTProductZerosAppendixIrreducibilityListEngine
import Suite.PPTProductZerosAppendixSimpleRoots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

open Polynomial
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem appendix_list_degree_le {R : Type} [CommRing R] [Nontrivial R] (p : List R) :
    (appendixListPoly p).natDegree ≤ p.length-1 := by
  induction p with
  | nil => simp [appendixListPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [appendixListPoly]
    | cons d ds =>
      simp only [appendixListPoly, List.length_cons] at ih ⊢
      apply natDegree_add_le_of_degree_le (by simp)
      have h := natDegree_mul_le_of_le (p:=(X : R[X])) (m:=1) (by simp) ih
      simpa [Nat.add_comm] using h

private theorem appendix_list_exact_degree {R : Type} [CommRing R] [Nontrivial R] (p : List R) (n : ℕ)
    (e : p.length - 1 = n) (h : (appendixListPoly p).coeff n ≠ 0) :
    (appendixListPoly p).natDegree = n :=
  le_antisymm ((appendix_list_degree_le p).trans e.le) (le_natDegree_of_ne_zero h)

private def field31R (n : ℕ) : List (ZMod 31) :=
  (#[[0,1],
     [19,28,22,6,4,3,11,16,24,25,14,1,18,13,8],
     [2,29,6,4,5,18,18,4,10,4,25,8,11,0,15],
     [19,15,11,18,26,3,10,5,13,27,15,25,25,26,19],
     [23,20,14,29,0,20,17,11,0,23,11,28,5,17,6],
     [0,6,30,30,25,25,16,21,26,20,29,16,11,0,3],
     [18,8,3,26,9,4,7,24,19,2,5,10,16,8,22],
     [1,12,2,18,27,3,1,21,21,7,4,3,18,1,14]][n]?).getD []
private def field31U (n : ℕ) : List (ZMod 31) :=
  (#[[9,22,0,8,16,10,16,5,17,19,0,19,11,4],
     [2,7,24,1,12,28,1,13,2,10,13,10,23,30],
     [28,17,11,8,13,15,29,14,20,9,14,11,27,11],
     [9,7,27,20,30,28,22,4,25,16,18,24,11,2],
     [1,27,28,6,13,3,13,0,23,18,5,19,27,5],
     [26,28,10,12,25,2,10,14,28,14,21,18,0,20],
     [15,0,21,20,26,4,26,12,21,12,1,16,9]][n]?).getD []
private def field31V (n : ℕ) : List (ZMod 31) :=
  (#[[11,13,1,29,4,0,30,21,12,2,9,16,7,13,15],
     [15,13,19,5,4,13,9,5,16,21,29,24,16,15,29],
     [10,9,11,2,23,4,23,11,16,26,29,18,3,15,19],
     [1,10,7,13,0,26,12,19,1,0,9,29,29,6,10],
     [12,14,25,28,15,20,12,25,2,13,12,17,9,22,19],
     [21,4,4,3,9,0,8,20,20,5,15,8,4,28,16],
     [17,2,16,22,19,3,2,30,8,4,7,21,25,6]][n]?).getD []

private def field61BR (n : ℕ) : List (ZMod 61) :=
  (#[[0,1],
     [55,7,22,49,47,3,1,5,38,29,57,23,50,33],
     [40,42,15,7,52,40,35,2,5,36,48,43,40,59],
     [30,31,58,23,39,38,19,13,16,18,7,54,0,43],
     [60,28,29,44,8,39,29,29,60,14,23,0,10,2],
     [14,49,26,14,39,2,13,49,43,60,58,44,41,4],
     [10,1,20,54,11,32,59,27,23,56,1,49,51,47],
     [9,16,28,36,36,38,15,12,30,1,16,1,57,10]][n]?).getD []
private def field61BU (n : ℕ) : List (ZMod 61) :=
  (#[[34,56,53,43,29,49,40,3,19,29,27,56,23],
     [25,46,42,40,14,25,54,4,39,27,36,17,20],
     [50,52,8,26,3,26,7,17,35,39,5,58,54],
     [47,36,48,17,58,24,13,41,5,4,39,15,31],
     [59,32,35,55,48,13,23,18,11,12,18,39,50],
     [47,40,36,22,1,35,39,18,23,30,38,53,43],
     [35,58,52,55,58,8,15,49,21,19,50,21,32]][n]?).getD []
private def field61BV (n : ℕ) : List (ZMod 61) :=
  (#[[17,0,6,25,13,15,15,16,42,25,44,14,15,3],
     [52,38,25,25,7,47,10,2,34,58,25,41,35,10],
     [39,9,59,47,1,53,29,25,37,4,26,27,22,3],
     [14,2,43,21,35,14,49,59,43,24,5,16,8,15],
     [41,22,24,58,50,24,54,29,48,12,14,15,15,18],
     [23,45,21,58,30,52,42,37,13,49,42,14,45,51],
     [28,4,60,25,33,47,18,41,39,54,14,3,7,9]][n]?).getD []

private def field11BR (n : ℕ) : List (ZMod 11) :=
  (#[[0,1],
     [0,0,0,0,0,0,0,0,0,0,0,1],
     [9,10,4,8,8,9,6,10,4,7,10,4,6],
     [8,0,2,3,6,6,10,6,6,6,8,1],
     [4,7,1,2,5,1,6,10,4,1,6,6,5],
     [0,3,2,7,2,5,8,9,8,7,9,7,9],
     [10,2,9,1,9,7,10,8,0,2,4,9,9]][n]?).getD []
private def field11BU (n : ℕ) : List (ZMod 11) :=
  (#[[10,6,3,1,8,4,6,10,4,8,1],
     [2,6,4,5,1,1,10,8,3,10,5,3],
     [2,5,6,1,5,0,2,10,0,3,10],
     [2,1,3,0,9,5,2,10,7,0,5,4],
     [10,1,3,10,5,8,5,4,7,7,6,4],
     [3,5,1,6,0,2,8,2,3,2,2,1]][n]?).getD []
private def field11BV (n : ℕ) : List (ZMod 11) :=
  (#[[1,0,3,9,10,7,8,1,2,1,0,5,10],
     [4,8,9,0,4,6,6,10,10,10,0,6,5],
     [10,5,9,3,10,4,4,0,7,0,6,9,1],
     [9,4,3,0,7,6,10,6,8,7,9,2,8],
     [8,2,9,1,9,10,5,9,10,2,2,6,2],
     [7,3,5,5,5,3,8,1,0,10,1,5,6]][n]?).getD []

private def field11AR (n : ℕ) : List (ZMod 11) :=
  (#[[0,1],
     [10,10]][n]?).getD []
private def field11AU (n : ℕ) : List (ZMod 11) :=
  (#[[5]][n]?).getD []
private def field11AV (n : ℕ) : List (ZMod 11) :=
  (#[[4,8]][n]?).getD []

theorem pencil_appendix_mod31_degree : (pencilAppendixModPoly 31).natDegree = 15 :=
  pencil_appendix_poly_degree_and_monic.2.natDegree_map _ |>.trans
    pencil_appendix_poly_degree_and_monic.1

theorem pencil_appendix_mod31_irreducible : Irreducible (pencilAppendixModPoly 31) := by
  have dg := pencil_appendix_mod31_degree
  rw [pencil_appendix_mod_poly_literal] at dg ⊢
  apply appendix_irreducible_of_checked_lists _ field31R field31U field31V 7
  · rw [dg]; decide
  · rw [dg]
  · rfl
  · native_decide
  · native_decide

theorem pencil_appendix_factor61_large_degree :
    pencilAppendixFactor61Large.natDegree = 14 := by
  unfold pencilAppendixFactor61Large
  refine appendix_list_exact_degree _ _ rfl ?_
  simp [appendixListPoly, coeff_X_mul, coeff_one]

theorem pencil_appendix_factor61_large_irreducible :
    Irreducible pencilAppendixFactor61Large := by
  have dg := pencil_appendix_factor61_large_degree
  unfold pencilAppendixFactor61Large at dg ⊢
  apply appendix_irreducible_of_checked_lists _ field61BR field61BU field61BV 7
  · rw [dg] <;> decide
  · rw [dg] <;> decide
  · rfl
  · native_decide
  · native_decide

theorem pencil_appendix_factor11_large_degree :
    pencilAppendixFactor11Large.natDegree = 13 := by
  unfold pencilAppendixFactor11Large
  refine appendix_list_exact_degree _ _ rfl ?_
  simp [appendixListPoly, coeff_X_mul, coeff_one]

theorem pencil_appendix_factor11_large_irreducible :
    Irreducible pencilAppendixFactor11Large := by
  have dg := pencil_appendix_factor11_large_degree
  unfold pencilAppendixFactor11Large at dg ⊢
  apply appendix_irreducible_of_checked_lists _ field11BR field11BU field11BV 6
  · rw [dg] <;> decide
  · rw [dg] <;> decide
  · rfl
  · native_decide
  · native_decide

theorem pencil_appendix_factor11_small_degree :
    pencilAppendixFactor11Small.natDegree = 2 := by
  unfold pencilAppendixFactor11Small
  refine appendix_list_exact_degree _ _ rfl ?_
  simp [appendixListPoly, coeff_X_mul, coeff_one]

theorem pencil_appendix_factor11_small_irreducible :
    Irreducible pencilAppendixFactor11Small := by
  have dg := pencil_appendix_factor11_small_degree
  unfold pencilAppendixFactor11Small at dg ⊢
  apply appendix_irreducible_of_checked_lists _ field11AR field11AU field11AV 1
  · rw [dg] <;> decide
  · rw [dg] <;> decide
  · rfl
  · native_decide
  · native_decide

theorem pencil_appendix_factor61_small_degree :
    pencilAppendixFactor61Small.natDegree = 1 := by
  unfold pencilAppendixFactor61Small
  refine appendix_list_exact_degree _ _ rfl ?_
  simp [appendixListPoly, coeff_X_mul, coeff_one]

theorem pencil_appendix_factor61_small_irreducible :
    Irreducible pencilAppendixFactor61Small := by
  apply irreducible_of_degree_eq_one
  have d := pencil_appendix_factor61_small_degree
  have hn : pencilAppendixFactor61Small ≠ 0 := by
    intro h; simp [h] at d
  rw [degree_eq_natDegree hn, d]
  rfl

theorem pencil_appendix_modular_patterns_exact :
    (Squarefree (pencilAppendixModPoly 31) ∧ Irreducible (pencilAppendixModPoly 31) ∧
      (pencilAppendixModPoly 31).natDegree = 15) ∧
    (Squarefree (pencilAppendixModPoly 61) ∧
      pencilAppendixModPoly 61 = pencilAppendixFactor61Small*pencilAppendixFactor61Large ∧
      Irreducible pencilAppendixFactor61Small ∧ Irreducible pencilAppendixFactor61Large ∧
      pencilAppendixFactor61Small.natDegree = 1 ∧ pencilAppendixFactor61Large.natDegree = 14) ∧
    (Squarefree (pencilAppendixModPoly 11) ∧
      pencilAppendixModPoly 11 = pencilAppendixFactor11Small*pencilAppendixFactor11Large ∧
      Irreducible pencilAppendixFactor11Small ∧ Irreducible pencilAppendixFactor11Large ∧
      pencilAppendixFactor11Small.natDegree = 2 ∧ pencilAppendixFactor11Large.natDegree = 13) := by
  exact ⟨⟨(show (pencilAppendixModPoly 31).Separable from pencil_appendix_mod_31_squarefree_cert).squarefree,
      pencil_appendix_mod31_irreducible, pencil_appendix_mod31_degree⟩,
    ⟨(show (pencilAppendixModPoly 61).Separable from pencil_appendix_mod_61_squarefree_cert).squarefree,
      pencil_appendix_mod_61_exact_factorization, pencil_appendix_factor61_small_irreducible,
      pencil_appendix_factor61_large_irreducible,pencil_appendix_factor61_small_degree,
      pencil_appendix_factor61_large_degree⟩,
    ⟨(show (pencilAppendixModPoly 11).Separable from pencil_appendix_mod_11_squarefree_cert).squarefree,
      pencil_appendix_mod_11_exact_factorization,pencil_appendix_factor11_small_irreducible,
      pencil_appendix_factor11_large_irreducible,pencil_appendix_factor11_small_degree,
      pencil_appendix_factor11_large_degree⟩⟩

/-- Monic irreducible reduction implies integral irreducibility. This is the
argument in Mathlib Algebra.Polynomial.Eval.Irreducible (not in the cached imports). -/
private theorem appendix_monic_irreducible_reduction (p : ℤ[X]) (hm : p.Monic)
    (h : Irreducible (p.map (Int.castRingHom (ZMod 31)))) : Irreducible p := by
  let φ := Int.castRingHom (ZMod 31)
  refine ⟨h.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b e => ?_⟩
  have q := (leadingCoeff_mul a b).symm
  rw [← e, hm.leadingCoeff] at q
  refine (h.isUnit_or_isUnit <| (congrArg (Polynomial.map φ) e).trans (Polynomial.map_mul φ)).imp ?_ ?_ <;>
    apply isUnit_of_isUnit_leadingCoeff_of_isUnit_map <;>
    apply isUnit_of_mul_eq_one
  · exact q
  · rw [mul_comm]
    exact q

theorem pencil_appendix_irreducible_over_Q :
    Irreducible (pencilAppendixPoly.map (algebraMap ℤ ℚ)) :=
  (pencil_appendix_poly_degree_and_monic.2.irreducible_iff_irreducible_map_fraction_map).mp
    (appendix_monic_irreducible_reduction _ pencil_appendix_poly_degree_and_monic.2
      pencil_appendix_mod31_irreducible)

#print axioms pencil_appendix_modular_patterns_exact
#print axioms pencil_appendix_irreducible_over_Q
#print axioms pencil_appendix_mod31_irreducible
#print axioms pencil_appendix_factor61_small_irreducible
#print axioms pencil_appendix_factor61_large_irreducible
#print axioms pencil_appendix_factor11_small_irreducible
#print axioms pencil_appendix_factor11_large_irreducible
end LeanSuite.PPTSlot

