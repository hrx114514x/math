import Suite.PPTProductZerosAppendixSplitMonicRootReduction
import Mathlib.FieldTheory.SplittingField.Construction

open Polynomial
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 700000

private theorem appendix_map_linear_prod {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (m : Multiset A) :
    Polynomial.map φ ((m.map fun z => X-C z).prod) =
      ((m.map φ).map fun z => X-C z).prod := by
  rw [← coe_mapRingHom, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp

/-- If a monic polynomial splits over a field extension, then it is already
a product of all its linear factors over the ring of integral elements. -/
theorem appendix_integral_closure_monic_complete_roots
    {R L : Type} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
    (f : R[X]) (hf : f.Monic) (spl : f.Splits (algebraMap R L)) :
    (f.map (algebraMap R (integralClosure R L))).roots.card =
      (f.map (algebraMap R (integralClosure R L))).natDegree := by
  classical
  let I := integralClosure R L
  let ι : I →+* L := I.val.toRingHom
  let fI := f.map (algebraMap R I)
  let fL := f.map (algebraMap R L)
  have mapIL : fI.map ι = fL := by
    rw [Polynomial.map_map]
    rfl
  have hsplit : ((fL.roots.map fun z => X-C z).prod) = fL :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
      (Polynomial.natDegree_eq_card_roots' spl).symm
  let lift (z : L) : I := if h : z ∈ I then ⟨z,h⟩ else 0
  let m : Multiset I := fL.roots.map lift
  have hm : m.map ι = fL.roots := by
    change (fL.roots.map lift).map ι = fL.roots
    rw [Multiset.map_map]
    calc
      fL.roots.map (ι ∘ lift) = fL.roots.map id := by
        apply Multiset.map_congr rfl
        intro z hz
        have hi : z ∈ I := roots_mem_integralClosure hf hz
        simp [Function.comp_def, lift, hi, ι]
      _ = fL.roots := Multiset.map_id' _
  have hh : ((m.map fun z => X-C z).prod) = fI :=
    Polynomial.map_injective ι (fun _ _ e => Subtype.ext e) (by
      rw [appendix_map_linear_prod, hm, hsplit, mapIL])
  have hr : fI.roots = m := by rw [← hh,roots_multiset_prod_X_sub_C]
  change fI.roots.card = fI.natDegree
  rw [hr, ← hh, natDegree_multiset_prod_X_sub_C_eq_card]

/-- Specialization of root reduction to the actual integral closure. The residue
map and separable reduction are inputs; a Galois lift is not an input here. -/
def appendix_integral_closure_root_reduction_equiv
    {R L k : Type} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [Field k]
    (f : R[X]) (hf : f.Monic) (spl : f.Splits (algebraMap R L))
    (ρ : integralClosure R L →+* k)
    (sep : ((f.map (algebraMap R (integralClosure R L))).map ρ).Separable) :
    appendixIntegralRoot (f.map (algebraMap R (integralClosure R L))) ≃
      appendixIntegralRoot ((f.map (algebraMap R (integralClosure R L))).map ρ) :=
  appendix_split_monic_root_reduction_equiv ρ _ (hf.map _)
    (appendix_integral_closure_monic_complete_roots f hf spl) sep

#print axioms appendix_integral_closure_monic_complete_roots
#print axioms appendix_integral_closure_root_reduction_equiv
end
end LeanSuite.PPTSlot

