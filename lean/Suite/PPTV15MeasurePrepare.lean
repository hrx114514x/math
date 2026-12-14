import Suite.PPTV15ChoiPSD
import Suite.PPTV15CompletionPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" => Matrix A A ℂ
local notation "N" => Matrix B B ℂ

def prepareMap (D : M) (E : N) : M→ₗ[ℂ] N where
  toFun X := (D*X).trace • E
  map_add' X Y := by rw [Matrix.mul_add,Matrix.trace_add,add_smul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.trace_smul,smul_smul]; rfl

theorem trace_mul_matrixUnit (D : M) (i j : A) :
    (D*Matrix.stdBasisMatrix i j (1:ℂ)).trace=D j i := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.stdBasisMatrix,Matrix.of_apply]
  change (∑ a, ∑ k, D a k*(if i=k ∧ j=a then 1 else 0))=D j i
  have e (a : A) : (∑ k, D a k*(if i=k ∧ j=a then 1 else 0))=if a=j then D a i else 0 := by
    by_cases h : a=j
    · subst a
      simp only [and_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · simp [h,Ne.symm h]
  simp_rw [e]
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ h
    simp [h]
  · simp

/-- Actual measure-and-prepare Choi matrix is a single product of
positive semidefinite matrices (so is separable even without an
orthogonal decomposition into rank-one summands). -/
theorem prepareMap_choi (D : M) (E : N) :
    PPTChoi.choi (prepareMap D E)=Dᵀ ⊗ₖ E := by
  ext i j
  change ((D*Matrix.stdBasisMatrix i.1 j.1 (1:ℂ)).trace)*E i.2 j.2=D j.1 i.1*E i.2 j.2
  rw [trace_mul_matrixUnit]

theorem prepareMap_choi_ppt (D : M) (E : N)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (sD : Dᵀ=D) (sE : Eᵀ=E) :
    (PPTChoi.choi (prepareMap D E)).PosSemidef ∧
      ptWord (PPTChoi.choi (prepareMap D E))=PPTChoi.choi (prepareMap D E) ∧
      ptLabel (PPTChoi.choi (prepareMap D E))=PPTChoi.choi (prepareMap D E) := by
  rw [prepareMap_choi,sD]
  refine ⟨kronecker_psd_explicit D E hD hE,?_,?_⟩
  · have h : ptWord (D ⊗ₖ E)=D ⊗ₖ Eᵀ := rfl
    rw [h,sE]
  · have h : ptLabel (D ⊗ₖ E)=Dᵀ ⊗ₖ E := rfl
    rw [h,sD]

#print axioms prepareMap_choi
#print axioms prepareMap_choi_ppt
end
end LeanSuite.PPTSlot
