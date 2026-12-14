import Suite.PPTProductZerosAppendixCycleTypesSymmetricGroup
import Suite.PPTProductZerosAppendixModularPatternsExact
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial Equiv
namespace LeanSuite.PPTSlot
noncomputable section

def pencilAppendixRationalPoly : ℚ[X] := pencilAppendixPoly.map (algebraMap ℤ ℚ)

local instance appendix_rat_splits : Fact (pencilAppendixRationalPoly.Splits (algebraMap ℚ ℂ)) :=
  ⟨IsAlgClosed.splits_codomain _⟩

abbrev PencilAppendixComplexRoot := pencilAppendixRationalPoly.rootSet ℂ
local instance : DecidableEq PencilAppendixComplexRoot := Classical.decEq _
local instance : Fintype PencilAppendixComplexRoot := Fintype.ofFinite _

def pencilAppendixGaloisRootAction :
    pencilAppendixRationalPoly.Gal →* Perm PencilAppendixComplexRoot :=
  Polynomial.Gal.galActionHom pencilAppendixRationalPoly ℂ

theorem pencil_appendix_rational_to_complex_eq :
    pencilAppendixRationalPoly.map (algebraMap ℚ ℂ) = pencilAppendixComplexPoly := by
  unfold pencilAppendixRationalPoly pencilAppendixComplexPoly pencilAppendixRealPoly
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1

theorem pencil_appendix_actual_galois_root_count :
    Fintype.card PencilAppendixComplexRoot = 15 := by
  obtain ⟨r,mono,_,_,hr⟩ := pencil_appendix_no_additional_complex_roots
  have pn : pencilAppendixRationalPoly ≠ 0 := pencil_appendix_irreducible_over_Q.ne_zero
  have hh (z : ℂ) : z ∈ pencilAppendixRationalPoly.rootSet ℂ ↔
      ∃ i, (r i : ℂ) = z := by
    rw [Polynomial.mem_rootSet_of_ne pn, Polynomial.aeval_def,
      ← Polynomial.eval_map, pencil_appendix_rational_to_complex_eq]
    exact hr z
  let f : Fin 15 → PencilAppendixComplexRoot :=
    fun i => ⟨(r i : ℂ), (hh _).mpr ⟨i,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ e =>
    mono.injective (Complex.ofReal_injective (congrArg Subtype.val e))
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨i,hi⟩ := (hh z.val).mp z.property
    exact ⟨i,Subtype.ext hi⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem pencil_appendix_actual_galois_root_transitive :
    ∀ x y : PencilAppendixComplexRoot,
      ∃ g ∈ pencilAppendixGaloisRootAction.range, g x = y := by
  have ht := Polynomial.Gal.galAction_isPretransitive pencilAppendixRationalPoly ℂ
    pencil_appendix_irreducible_over_Q
  intro x y
  obtain ⟨g,eg⟩ := ht.exists_smul_eq x y
  exact ⟨pencilAppendixGaloisRootAction g,⟨g,rfl⟩,eg⟩

/-- Only the two characteristic-zero cycle-element lifts remain as hypotheses.
The modular factorizations alone do not produce these witnesses here. -/
theorem pencil_appendix_galois_full_symmetric_given_cycle_lifts
    (lift61 : ∃ g : pencilAppendixRationalPoly.Gal,
      (pencilAppendixGaloisRootAction g).cycleType = {14})
    (lift11 : ∃ g : pencilAppendixRationalPoly.Gal,
      (pencilAppendixGaloisRootAction g).cycleType = ({2,13} : Multiset ℕ)) :
    Function.Bijective pencilAppendixGaloisRootAction := by
  obtain ⟨g,hg⟩ := lift61
  obtain ⟨h,hh⟩ := lift11
  have full := appendix_transitive_cycle_types_force_symmetric pencilAppendixGaloisRootAction.range
    pencil_appendix_actual_galois_root_count pencil_appendix_actual_galois_root_transitive
    (pencilAppendixGaloisRootAction g) (pencilAppendixGaloisRootAction h)
    ⟨g,rfl⟩ ⟨h,rfl⟩ hg hh
  refine ⟨Polynomial.Gal.galActionHom_injective _ _, fun k => ?_⟩
  have hk : k ∈ pencilAppendixGaloisRootAction.range := full.symm ▸ Subgroup.mem_top k
  exact hk

#print axioms pencil_appendix_actual_galois_root_count
#print axioms pencil_appendix_actual_galois_root_transitive
#print axioms pencil_appendix_galois_full_symmetric_given_cycle_lifts
end
end LeanSuite.PPTSlot

