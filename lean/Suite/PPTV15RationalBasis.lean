import Suite.PPTV15RationalProjector
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Determinant

namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq F]

theorem rationalGram_invertible_of_injective (P : Matrix D F ℚ)
    (h : Function.Injective fun v : F→ℚ => P*ᵥv) :
    IsUnit (Pᵀ*P).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hz' : LinearMap.det (Pᵀ*P).mulVecLin=0 := by
    rw [← Matrix.toLin'_apply',LinearMap.det_toLin']
    exact hz
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero hz'
  rw [Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot.mpr h] at hk
  exact (lt_irrefl _ hk)

/-- Applying the exact rational projector formula to any actual
independent basis columns needs no separate invertibility hypothesis. -/
theorem exact_rational_basis_projector (P : Matrix D F ℚ)
    (h : Function.Injective fun v : F→ℚ => P*ᵥv) :
    (rationalGramProj P)ᵀ=rationalGramProj P ∧
      rationalGramProj P*rationalGramProj P=rationalGramProj P ∧
      ∀ v : D→ℚ, rationalGramProj P*ᵥv=v ↔ ∃ w : F→ℚ, P*ᵥw=v := by
  have e := rationalGram_invertible_of_injective P h
  exact ⟨rationalGramProj_transpose P,rationalGramProj_idempotent P e,rationalGramProj_fixes_iff P e⟩

#print axioms exact_rational_basis_projector
end
end LeanSuite.PPTSlot
