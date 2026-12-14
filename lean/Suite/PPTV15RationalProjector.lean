import Suite.PPTV15C0Gram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LeanSuite.PPTSlot
open scoped Matrix
noncomputable section
variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq F]

def rationalGramProj (P : Matrix D F ℚ) : Matrix D D ℚ :=
  P * (Pᵀ * P)⁻¹ * Pᵀ

theorem rationalGramProj_transpose (P : Matrix D F ℚ) :
    (rationalGramProj P)ᵀ = rationalGramProj P := by
  simp only [rationalGramProj,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv,Matrix.mul_assoc]

theorem rationalGramProj_on_columns (P : Matrix D F ℚ) (h : IsUnit (Pᵀ*P).det) :
    rationalGramProj P * P = P := by
  calc
    _ = P * ((Pᵀ*P)⁻¹*(Pᵀ*P)) := by simp only [rationalGramProj,Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ h,Matrix.mul_one]

theorem rationalGramProj_idempotent (P : Matrix D F ℚ) (h : IsUnit (Pᵀ*P).det) :
    rationalGramProj P * rationalGramProj P = rationalGramProj P := by
  conv_lhs =>
    arg 2
    unfold rationalGramProj
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rationalGramProj_on_columns P h]
  rfl

/-- The rational Gram formula fixes precisely the span of the chosen
basis columns. Both the projection and its symmetry are over Q. -/
theorem rationalGramProj_fixes_iff (P : Matrix D F ℚ) (h : IsUnit (Pᵀ*P).det)
    (v : D → ℚ) :
    rationalGramProj P *ᵥ v=v ↔ ∃ w : F→ℚ, P*ᵥw=v := by
  constructor
  · intro e
    refine ⟨(Pᵀ*P)⁻¹ *ᵥ (Pᵀ *ᵥ v),?_⟩
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  · rintro ⟨w,rfl⟩
    rw [Matrix.mulVec_mulVec,rationalGramProj_on_columns P h]

#print axioms rationalGramProj_fixes_iff
#print axioms rationalGramProj_transpose
end
end LeanSuite.PPTSlot
