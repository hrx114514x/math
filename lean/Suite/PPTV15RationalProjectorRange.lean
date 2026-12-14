import Suite.PPTV15RationalComplexSpan

namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq F]

theorem rational_projector_apply_into_span (E : Matrix D F ℚ) (v : D→ℂ) :
    ∃ x : F→ℂ, cplxRatBasis E*ᵥx = cplxRat (rationalGramProj E)*ᵥv := by
  let B := (((Eᵀ*E)⁻¹)*Eᵀ).map (Rat.castHom ℂ)
  refine ⟨B*ᵥv,?_⟩
  rw [Matrix.mulVec_mulVec]
  have h : cplxRatBasis E*B=cplxRat (rationalGramProj E) := by
    ext i j
    have e := (Rat.castHom ℂ).map_matrix_mul E (((Eᵀ*E)⁻¹)*Eᵀ) i j
    rw [← Matrix.mul_assoc] at e
    exact e.symm
  rw [h]

theorem rational_projector_column_mem {D F : Type} [Fintype D] [Fintype F]
    [DecidableEq D] [DecidableEq F] (E : Matrix D F ℚ) (K : Submodule ℂ (D→ℂ))
    (hK : ∀ w : F→ℂ, cplxRatBasis E*ᵥw∈K) (i : D) :
    (fun j => cplxRat (rationalGramProj E) j i)∈K := by
  obtain ⟨v,h⟩ := rational_projector_apply_into_span E (Pi.single i 1)
  rw [Matrix.mulVec_single_one] at h
  change (cplxRat (rationalGramProj E))ᵀ i∈K
  rw [← h]
  exact hK v

#print axioms rational_projector_column_mem
end
end LeanSuite.PPTSlot
