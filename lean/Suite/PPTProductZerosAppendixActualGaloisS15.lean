import Suite.PPTProductZerosAppendixActualRootReductionIntertwining
import Suite.PPTProductZerosAppendixResidueSurjectivity
import Suite.PPTProductZerosAppendixResidueFrobeniusCycleTypes

open Polynomial Equiv
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 900000

local instance appendixGaloisFinalDecEq (A : Type) : DecidableEq A := Classical.decEq _
local instance (priority := 2000) appendixGaloisFinalComplexRootDecEq :
    DecidableEq PencilAppendixComplexRoot :=
  LeanSuite.PPTSlot.instDecidableEqElemComplexPencilAppendixComplexRoot
local instance (priority := 2000) appendixGaloisFinalComplexRootFintype :
    Fintype PencilAppendixComplexRoot :=
  LeanSuite.PPTSlot.instFintypeElemComplexPencilAppendixComplexRoot
local instance appendixGaloisFinalFact61 : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance appendixGaloisFinalFact11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Actual characteristic-zero Frobenius cycle lift at a supplied prime of
the integral closure. Residue surjectivity is a theorem, not a hypothesis. -/
theorem pencil_appendix_actual_frobenius_cycle_lift {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace PencilAppendixCharZeroSplittingField q)
    (sep : (pencilAppendixModPoly q).Separable) :
    ∃ g : pencilAppendixRationalPoly.Gal,
      (pencilAppendixGaloisRootAction g).cycleType =
        (appendixRootFrobenius q (AppendixResidueField a) (pencilAppendixModPoly q)).cycleType := by
  let k := AppendixResidueField a
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) k
  obtain ⟨g,h,he⟩ := appendix_residue_restriction_is_surjective a τ
  refine ⟨g,appendix_intertwined_permutations_cycle_type
    (pencilAppendixActualRootReduction a sep) (pencilAppendixGaloisRootAction g)
    (appendixRootFrobenius q k (pencilAppendixModPoly q)) ?_⟩
  intro x
  apply Subtype.ext
  exact pencil_appendix_root_reduction_intertwines a sep g h τ he x

theorem pencil_appendix_actual_cycle_element_61 :
    ∃ g : pencilAppendixRationalPoly.Gal,
      (pencilAppendixGaloisRootAction g).cycleType = {14} := by
  let a := Classical.choice pencil_appendix_places_61_11.1
  obtain ⟨g,h⟩ := pencil_appendix_actual_frobenius_cycle_lift a
    pencil_appendix_mod_61_squarefree_cert
  exact ⟨g,h.trans (pencil_appendix_mod61_frobenius_cycle_type _
    (pencil_appendix_residue_polynomial_split a))⟩

theorem pencil_appendix_actual_cycle_element_11 :
    ∃ g : pencilAppendixRationalPoly.Gal,
      (pencilAppendixGaloisRootAction g).cycleType = ({2,13} : Multiset ℕ) := by
  let a := Classical.choice pencil_appendix_places_61_11.2
  obtain ⟨g,h⟩ := pencil_appendix_actual_frobenius_cycle_lift a
    pencil_appendix_mod_11_squarefree_cert
  exact ⟨g,h.trans (pencil_appendix_mod11_frobenius_cycle_type _
    (pencil_appendix_residue_polynomial_split a))⟩

/-- The full original Galois action on the complex roots of the paper's
integer polynomial, with no arithmetic lift assumptions. -/
theorem pencil_appendix_actual_galois_root_action_bijective :
    Function.Bijective pencilAppendixGaloisRootAction :=
  pencil_appendix_galois_full_symmetric_given_cycle_lifts pencil_appendix_actual_cycle_element_61
    pencil_appendix_actual_cycle_element_11

/-- Original appendix endpoint: the Galois group of the literal rational
polynomial is isomorphic, as a group, to the full symmetric group on 15. -/
def pencil_appendix_actual_galois_group_S15 :
    pencilAppendixRationalPoly.Gal ≃* Perm (Fin 15) := by
  let e : PencilAppendixComplexRoot ≃ Fin 15 :=
    Fintype.equivOfCardEq (pencil_appendix_actual_galois_root_count.trans (Fintype.card_fin 15).symm)
  let M : Perm PencilAppendixComplexRoot ≃* Perm (Fin 15) :=
    { toEquiv := e.permCongr
      map_mul' := fun x y => (e.permCongr_trans y x).symm }
  exact (MulEquiv.ofBijective pencilAppendixGaloisRootAction
    pencil_appendix_actual_galois_root_action_bijective).trans M

#print axioms pencil_appendix_actual_frobenius_cycle_lift
#print axioms pencil_appendix_actual_cycle_element_61
#print axioms pencil_appendix_actual_cycle_element_11
#print axioms pencil_appendix_actual_galois_group_S15
end
end LeanSuite.PPTSlot
