import Suite.PPTV23HSBlock
import Suite.PPTV23ClockSuperMatrix

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M

theorem superMatrix_entry_basis (F : E) (p q : K×K) :
    superMatrix F p q=F (Matrix.stdBasisMatrix q.1 q.2 1) p.1 p.2 := by
  unfold superMatrix
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rcases q with ⟨i,j⟩
  rw [Matrix.stdBasis_eq_stdBasisMatrix]
  change _=_
  simp [Matrix.stdBasis]

theorem hsPair_basis_right (X : M) (i j : K) :
    hsPair X (Matrix.stdBasisMatrix i j 1)=star (X i j) := by
  simp only [hsPair,Matrix.stdBasisMatrix,Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ h; simp [Ne.symm h]
    · simp
  · intro a _ h; simp [Ne.symm h]
  · simp

theorem hsPair_basis_left (X : M) (i j : K) :
    hsPair (Matrix.stdBasisMatrix i j 1) X=X i j := by
  simp only [hsPair,Matrix.stdBasisMatrix,Matrix.of_apply,apply_ite (star:ℂ→ℂ),star_one,star_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ h; simp [Ne.symm h]
    · simp
  · intro a _ h; simp [Ne.symm h]
  · simp

theorem superMatrix_selfAdjoint_hermitian (F : E) (h : HSSelfAdjoint F) :
    (superMatrix F).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply,superMatrix_entry_basis]
  simpa only [hsPair_basis_right,hsPair_basis_left] using
    h (Matrix.stdBasisMatrix p.1 p.2 1) (Matrix.stdBasisMatrix q.1 q.2 1)

#print axioms superMatrix_selfAdjoint_hermitian
end
end LeanSuite.PPTSlot
