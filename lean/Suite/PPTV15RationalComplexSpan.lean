import Suite.PPTV15RationalHermitian

namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq F]

def cplxRatBasis (P : Matrix D F ℚ) : Matrix D F ℂ := P.map (Rat.castHom ℂ)

theorem rationalProj_fixes_complex_span (P : Matrix D F ℚ)
    (h : Function.Injective fun w : F→ℚ => P*ᵥw) (x : F→ℂ) :
    cplxRat (rationalGramProj P) *ᵥ (cplxRatBasis P*ᵥx) = cplxRatBasis P*ᵥx := by
  rw [Matrix.mulVec_mulVec]
  have e : cplxRat (rationalGramProj P)*cplxRatBasis P=cplxRatBasis P := by
    ext i j
    have hM := rationalGramProj_on_columns P (rationalGram_invertible_of_injective P h)
    have ee := (Rat.castHom ℂ).map_matrix_mul (rationalGramProj P) P i j
    rw [hM] at ee
    exact ee.symm
  rw [e]

/-- A rational basis for a complex subspace gives an actual rational
Hermitian projector on that entire complex subspace, not merely on
vectors with rational coordinates. -/
theorem rational_hermitian_projector_of_complex_span (K : Submodule ℂ (D→ℂ))
    (P : Matrix D F ℚ) (h : Function.Injective fun w : F→ℚ => P*ᵥw)
    (hK : ∀ v, v∈K → ∃ x : F→ℂ, cplxRatBasis P*ᵥx=v) :
    ∃ X : Matrix D D ℚ, (cplxRat X).IsHermitian ∧ cplxRat X*cplxRat X=cplxRat X ∧
      ∀ v, v∈K → cplxRat X*ᵥv=v := by
  have ⟨h0,h1⟩ := rational_basis_projection_complex P h
  refine ⟨rationalGramProj P,h0,h1,?_⟩
  intro v hv
  obtain ⟨x,rfl⟩ := hK v hv
  exact rationalProj_fixes_complex_span P h x

#print axioms rational_hermitian_projector_of_complex_span
end
end LeanSuite.PPTSlot
