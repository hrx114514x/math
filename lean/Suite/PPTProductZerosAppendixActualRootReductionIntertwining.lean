import Suite.PPTProductZerosAppendixResidueRestriction

open Polynomial Equiv
open scoped NumberField
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 900000

private abbrev K₅ := PencilAppendixCharZeroSplittingField
private def pI : (𝓞 K₅)[X] := pencilAppendixPoly.map (algebraMap ℤ (𝓞 K₅))
private def pK : K₅[X] := pencilAppendixRationalPoly.map (algebraMap ℚ K₅)

private theorem pI_to_pK : pI.map (algebraMap (𝓞 K₅) K₅) = pK := by
  unfold pI pK pencilAppendixRationalPoly
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1

private theorem pI_monic : pI.Monic := pencil_appendix_poly_degree_and_monic.2.map _

private theorem pI_full_roots : pI.roots.card = pI.natDegree :=
  appendix_integral_closure_monic_complete_roots _ pencil_appendix_poly_degree_and_monic.2
    pencil_appendix_integral_splitting

private theorem pI_roots_map :
    pI.roots.map (algebraMap (𝓞 K₅) K₅) = pK.roots := by
  rw [← pI_to_pK]
  exact pI_monic.roots_map_of_card_eq_natDegree _ pI_full_roots

private theorem galoisRoot_mem_iff (x : K₅) :
    x ∈ pencilAppendixRationalPoly.rootSet K₅ ↔ x ∈ pK.roots := by
  classical
  rw [Polynomial.rootSet_def,Finset.mem_coe,Multiset.mem_toFinset]
  rfl

private def integralToSplittingRoot :
    appendixIntegralRoot pI ≃ pencilAppendixRationalPoly.rootSet K₅ := by
  let F : appendixIntegralRoot pI → pencilAppendixRationalPoly.rootSet K₅ := fun x =>
    ⟨(x.val:K₅),(galoisRoot_mem_iff _).mpr (pI_roots_map ▸ Multiset.mem_map_of_mem _ x.property)⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro x y e
    exact Subtype.ext (NumberField.RingOfIntegers.ext (congrArg (fun z : pencilAppendixRationalPoly.rootSet K₅ => z.val) e))
  · intro x
    have h := (galoisRoot_mem_iff x.val).mp x.property
    rw [← pI_roots_map] at h
    obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp h
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩

private theorem integralToSplittingRoot_val (x : appendixIntegralRoot pI) :
    (integralToSplittingRoot x).val = (x.val:K₅) := rfl

private theorem integralToSplittingRoot_symm_val (x : pencilAppendixRationalPoly.rootSet K₅) :
    ((integralToSplittingRoot.symm x).val:K₅) = x.val := by
  rw [← integralToSplittingRoot_val, Equiv.apply_symm_apply]

local instance : Fact (pencilAppendixRationalPoly.Splits (algebraMap ℚ ℂ)) :=
  ⟨IsAlgClosed.splits_codomain _⟩

private def complexToSplittingRoot :
    PencilAppendixComplexRoot ≃ pencilAppendixRationalPoly.rootSet K₅ :=
  (Polynomial.Gal.rootsEquivRoots pencilAppendixRationalPoly ℂ).symm

private theorem complexToSplittingRoot_apply_aut
    (g : pencilAppendixRationalPoly.Gal) (x : PencilAppendixComplexRoot) :
    (complexToSplittingRoot (pencilAppendixGaloisRootAction g x)).val =
      g (complexToSplittingRoot x).val := by
  change (complexToSplittingRoot (g • x)).val = _
  rw [Polynomial.Gal.smul_def]
  change ((Polynomial.Gal.rootsEquivRoots pencilAppendixRationalPoly ℂ).symm
    ((Polynomial.Gal.rootsEquivRoots pencilAppendixRationalPoly ℂ)
      (g • complexToSplittingRoot x))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

private def complexToIntegralRoot : PencilAppendixComplexRoot ≃ appendixIntegralRoot pI :=
  complexToSplittingRoot.trans integralToSplittingRoot.symm

private theorem complexToIntegralRoot_aut
    (g : pencilAppendixRationalPoly.Gal) (x : PencilAppendixComplexRoot) :
    (complexToIntegralRoot (pencilAppendixGaloisRootAction g x)).val =
      appendixRestrictionToIntegers g (complexToIntegralRoot x).val := by
  apply NumberField.RingOfIntegers.ext
  change ((integralToSplittingRoot.symm
    (complexToSplittingRoot (pencilAppendixGaloisRootAction g x))).val:K₅) =
      g (((integralToSplittingRoot.symm (complexToSplittingRoot x)).val):K₅)
  rw [integralToSplittingRoot_symm_val, integralToSplittingRoot_symm_val,
    complexToSplittingRoot_apply_aut]

variable {q : ℕ} [Fact q.Prime]

private def integralToResidueRoot (a : AppendixArithmeticPlace K₅ q)
    (sep : (pencilAppendixModPoly q).Separable) :
    appendixIntegralRoot pI ≃ (pencilAppendixModPoly q).rootSet (AppendixResidueField a) := by
  classical
  let ρ := appendixResidueReduction a
  have E : pI.map ρ = (pencilAppendixModPoly q).map (algebraMap (ZMod q) (AppendixResidueField a)) :=
    pencil_appendix_arithmetic_place_polynomial_reduction a
  have hm : (pI.map ρ).Separable := E.symm ▸ sep.map
  refine (appendix_split_monic_root_reduction_equiv ρ pI pI_monic pI_full_roots hm).trans ?_
  apply (Equiv.refl _).subtypeEquiv
  intro x
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
  change x ∈ (pI.map ρ).roots ↔ x ∈ ((pencilAppendixModPoly q).map _).roots
  rw [E]

private theorem integralToResidueRoot_val (a : AppendixArithmeticPlace K₅ q)
    (sep : (pencilAppendixModPoly q).Separable) (x : appendixIntegralRoot pI) :
    (integralToResidueRoot a sep x).val = appendixResidueReduction a x.val := rfl

/-- The actual reduction on roots, transported from the char-0 splitting
field to the complex root realization used for the Galois action. -/
def pencilAppendixActualRootReduction (a : AppendixArithmeticPlace K₅ q)
    (sep : (pencilAppendixModPoly q).Separable) :
    PencilAppendixComplexRoot ≃ (pencilAppendixModPoly q).rootSet (AppendixResidueField a) :=
  complexToIntegralRoot.trans (integralToResidueRoot a sep)

/-- The actual reduction-value intertwining, for a lift that acts compatibly
on the quotient. No existence of the lift is assumed by this lemma. -/
theorem pencil_appendix_root_reduction_intertwines (a : AppendixArithmeticPlace K₅ q)
    (sep : (pencilAppendixModPoly q).Separable) (g : pencilAppendixRationalPoly.Gal)
    (h : appendixDecompositionPreserves a g)
    (τ : AppendixResidueField a ≃ₐ[ZMod q] AppendixResidueField a)
    (he : appendixActualResidueRestriction a g h = τ.toRingEquiv)
    (x : PencilAppendixComplexRoot) :
    (pencilAppendixActualRootReduction a sep (pencilAppendixGaloisRootAction g x)).val =
      τ (pencilAppendixActualRootReduction a sep x).val := by
  change (integralToResidueRoot a sep (complexToIntegralRoot
      (pencilAppendixGaloisRootAction g x))).val =
    τ (integralToResidueRoot a sep (complexToIntegralRoot x)).val
  rw [integralToResidueRoot_val,integralToResidueRoot_val,complexToIntegralRoot_aut,
    ← appendix_actual_residue_restriction_reduce a g h,he]
  rfl

#print axioms pencil_appendix_root_reduction_intertwines
end
end LeanSuite.PPTSlot
