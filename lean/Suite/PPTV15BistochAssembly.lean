import Suite.PPTV15BistochDeficit

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)

def diagonalMatrixBlock (X : Matrix K K ℂ) (i : I) : Matrix (H i) (H i) ℂ :=
  X.submatrix (Sigma.mk i) (Sigma.mk i)

def assembledBlockChannel
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (X : Matrix K K ℂ) : Matrix K K ℂ :=
  Matrix.of fun p q => if h : p.1=q.1 then
    (∑ i, G i p.1 (diagonalMatrixBlock H X i)) p.2 (h.symm ▸ q.2) else 0

theorem diagonal_assembled (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (X : Matrix K K ℂ) (j : I) :
    diagonalMatrixBlock H (assembledBlockChannel H G X) j =
      ∑ i, G i j (diagonalMatrixBlock H X i) := by
  ext i j
  simp [diagonalMatrixBlock,assembledBlockChannel]

theorem matrix_trace_by_blocks (X : Matrix K K ℂ) :
    X.trace=∑ i, (diagonalMatrixBlock H X i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,diagonalMatrixBlock,Matrix.submatrix_apply,
    Fintype.sum_sigma]

theorem assembledBlockChannel_tp
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (ht : ∀ i (X : Matrix (H i) (H i) ℂ), ∑ j,(G i j X).trace=X.trace)
    (X : Matrix K K ℂ) : (assembledBlockChannel H G X).trace=X.trace := by
  rw [matrix_trace_by_blocks H, matrix_trace_by_blocks H X]
  simp_rw [diagonal_assembled,Matrix.trace_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => ht i _

theorem assembledBlockChannel_unital
    (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (hU : ∀ j, ∑ i,G i j 1=1) : assembledBlockChannel H G 1=1 := by
  have di (i : I) : diagonalMatrixBlock H (1:Matrix K K ℂ) i=1 := by
    ext a b
    by_cases e : a=b <;> simp [diagonalMatrixBlock,Matrix.one_apply,e,Sigma.mk.inj_iff]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases e : i=j
  · subst j
    simp [assembledBlockChannel,di,hU,Matrix.one_apply,Sigma.mk.inj_iff]
  · simp [assembledBlockChannel,Matrix.one_apply,Sigma.mk.inj_iff,e]

#print axioms assembledBlockChannel_tp
#print axioms assembledBlockChannel_unital
end
end LeanSuite.PPTSlot
