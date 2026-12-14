import Suite.GlueV13Reindex

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def swapTensor (X : Matrix (J × K) (J × K) ℂ) : Matrix (K × J) (K × J) ℂ :=
  X.submatrix (Equiv.prodComm K J) (Equiv.prodComm K J)

@[simp] theorem swapTensor_swapTensor (X : Matrix (J × K) (J × K) ℂ) :
    swapTensor (swapTensor X) = X := rfl

theorem swapTensor_pt (X : Matrix (J × K) (J × K) ℂ) :
    localPT (swapTensor X) = swapTensor (localPT X)ᵀ := rfl

theorem swapTensor_ppt {X : Matrix (J × K) (J × K) ℂ}
    (hX : X.PosSemidef) (hT : (localPT X).PosSemidef) :
    (swapTensor X).PosSemidef ∧ (localPT (swapTensor X)).PosSemidef := by
  refine ⟨hX.submatrix _,?_⟩
  rw [swapTensor_pt]
  exact hT.transpose.submatrix _

theorem swapTensor_extreme {X : Matrix (J × K) (J × K) ℂ} (h : localExtreme X) :
    localExtreme (swapTensor X) := by
  intro Y Z hYZ hY hZ hYT hZT
  have hh : swapTensor Y + swapTensor Z = X := by
    change swapTensor (Y+Z) = _
    rw [hYZ,swapTensor_swapTensor]
  obtain ⟨p,hp⟩ := swapTensor_ppt hY hYT
  obtain ⟨q,hq⟩ := swapTensor_ppt hZ hZT
  obtain ⟨r,hr,he⟩ := h _ _ hh p q hp hq
  have ee := congrArg swapTensor he
  rw [swapTensor_swapTensor] at ee
  exact ⟨r,hr,ee⟩

theorem swapTensor_rank (X : Matrix (J × K) (J × K) ℂ) :
    (swapTensor X).rank = X.rank := by rw [swapTensor,Matrix.rank_submatrix]

theorem swapTensor_pt_rank (X : Matrix (J × K) (J × K) ℂ) :
    (localPT (swapTensor X)).rank = (localPT X).rank := by
  rw [swapTensor_pt,swapTensor_rank,Matrix.rank_transpose]

@[simp] theorem swapTensor_margL (X : Matrix (J × K) (J × K) ℂ) :
    marginalL (swapTensor X) = marginalR X := rfl
@[simp] theorem swapTensor_margR (X : Matrix (J × K) (J × K) ℂ) :
    marginalR (swapTensor X) = marginalL X := rfl

theorem swapTensor_range_product (X : Matrix (J × K) (J × K) ℂ) (a : J → ℂ) (b : K → ℂ)
    (h : tensorVec a b ∈ LinearMap.range X.mulVecLin) :
    tensorVec b a ∈ LinearMap.range (swapTensor X).mulVecLin := by
  have he : tensorVec b a = (tensorVec a b) ∘ Equiv.prodComm K J := by
    ext i
    simp [tensorVec,mul_comm]
  rw [he]
  exact submatrix_equiv_range (Equiv.prodComm K J) X _ h

#print axioms swapTensor_extreme
end LeanSuite.GlueV10
