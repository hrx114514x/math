import Suite.PPTV15RationalBasis
import Mathlib.Data.Complex.Basic

namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq F]

def cplxRat (X : Matrix D D ℚ) : Matrix D D ℂ := X.map (Rat.castHom ℂ)

theorem cplxRat_mul (X Y : Matrix D D ℚ) :
    cplxRat (X*Y)=cplxRat X*cplxRat Y := by
  ext i j
  exact
    (Rat.castHom ℂ).map_matrix_mul X Y i j

theorem cplxRat_transpose (X : Matrix D D ℚ) :
    cplxRat Xᵀ=(cplxRat X)ᴴ := by
  ext i j
  simp [cplxRat,Matrix.conjTranspose_apply]

theorem rational_basis_projection_complex (P : Matrix D F ℚ)
    (h : Function.Injective fun v : F→ℚ => P*ᵥv) :
    (cplxRat (rationalGramProj P)).IsHermitian ∧
      cplxRat (rationalGramProj P)*cplxRat (rationalGramProj P)=cplxRat (rationalGramProj P) := by
  obtain ⟨hs,hi,_⟩ := exact_rational_basis_projector P h
  refine ⟨?_,?_⟩
  · change (cplxRat (rationalGramProj P))ᴴ=_
    rw [← cplxRat_transpose,hs]
  · rw [← cplxRat_mul,hi]

#print axioms rational_basis_projection_complex
end
end LeanSuite.PPTSlot
