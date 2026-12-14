import Suite.GlueV11Actual
import Suite.PPTV23PositiveOpen
namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
open LeanSuite.GlueV10 (marginalL marginalR marginalL_add marginalR_add marginalL_smul marginalR_smul)
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def regularizeMatrix {K : Type} [DecidableEq K] (X : Matrix K K ℂ) (t : ℝ) :=
  X+(t:ℂ)•(1:Matrix K K ℂ)

theorem regularizeMatrix_posDef {K : Type} [Fintype K] [DecidableEq K]
    (X : Matrix K K ℂ) (hX : X.PosSemidef) (t : ℝ) (ht : 0<t) :
    (regularizeMatrix X t).PosDef := by
  unfold regularizeMatrix
  rw [add_comm]
  have pp : ((t:ℂ)•(1:Matrix K K ℂ)).PosDef := by
    rw [show (t:ℂ)•(1:Matrix K K ℂ)=Matrix.diagonal (fun _ : K => (t:ℂ)) by
      ext i j
      by_cases e : i=j <;> simp [e,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply]]
    exact Matrix.posDef_diagonal_iff.mpr (fun _ => Complex.pos_iff.mpr ⟨ht,by simp⟩)
  exact pp.add_posSemidef hX

theorem marginalL_regularizeMatrix (X : Matrix (I×J) (I×J) ℂ) (t : ℝ) :
    marginalL (regularizeMatrix X t) = regularizeMatrix (marginalL X) ((Fintype.card J:ℝ)*t) := by
  unfold regularizeMatrix
  rw [marginalL_add]
  congr 1
  ext i j
  by_cases e : i=j
  · subst j
    simp [marginalL,Matrix.smul_apply,Matrix.one_apply,nsmul_eq_mul]
  · simp [marginalL,Matrix.smul_apply,Matrix.one_apply,e]

theorem marginalR_regularizeMatrix (X : Matrix (I×J) (I×J) ℂ) (t : ℝ) :
    marginalR (regularizeMatrix X t) = regularizeMatrix (marginalR X) ((Fintype.card I:ℝ)*t) := by
  unfold regularizeMatrix
  rw [marginalR_add]
  congr 1
  ext i j
  by_cases e : i=j
  · subst j
    simp [marginalR,Matrix.smul_apply,Matrix.one_apply,nsmul_eq_mul]
  · simp [marginalR,Matrix.smul_apply,Matrix.one_apply,e]

theorem assoc_submatrix_regularizeMatrix {K : Type} [Fintype K] [DecidableEq K]
    (X : Matrix (I×J) (I×J) ℂ) (t : ℝ) (e : K ≃ I×J) :
    (regularizeMatrix X t).submatrix e e = regularizeMatrix (X.submatrix e e) t := by
  ext i j
  simp [regularizeMatrix,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,e.injective.eq_iff]

#print axioms regularizeMatrix_posDef
#print axioms marginalL_regularizeMatrix
#print axioms marginalR_regularizeMatrix
#print axioms assoc_submatrix_regularizeMatrix
end
end LeanSuite.PPTSlot
