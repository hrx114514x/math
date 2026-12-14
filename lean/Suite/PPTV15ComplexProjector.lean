import Suite.PPTV15C0Gram
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Determinant

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D : Type} [Fintype D]
local notation "W" => D→ℂ

def actualBasisMatrix (K : Submodule ℂ W) :
    Matrix D (Fin (Module.finrank ℂ K)) ℂ :=
  fun i j => (Module.finBasis ℂ K j : W) i

theorem actualBasisMatrix_mulVec (K : Submodule ℂ W) (x : Fin (Module.finrank ℂ K)→ℂ) :
    actualBasisMatrix K*ᵥx=((Module.finBasis ℂ K).equivFun.symm x : W) := by
  rw [Basis.equivFun_symm_apply]
  ext i
  simp [Matrix.mulVec,dotProduct,actualBasisMatrix,mul_comm]

theorem actualBasisMatrix_inj (K : Submodule ℂ W) :
    Function.Injective fun x => actualBasisMatrix K*ᵥ x := by
  intro x y h
  change actualBasisMatrix K*ᵥx=actualBasisMatrix K*ᵥy at h
  rw [actualBasisMatrix_mulVec,actualBasisMatrix_mulVec] at h
  exact (Module.finBasis ℂ K).equivFun.symm.injective (Subtype.ext h)

theorem complexGram_invertible_of_injective {F : Type} [Fintype F] [DecidableEq F]
    (P : Matrix D F ℂ) (h : Function.Injective fun v : F→ℂ => P*ᵥv) :
    IsUnit (Pᴴ*P).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hz' : LinearMap.det (Pᴴ*P).mulVecLin=0 := by
    rw [← Matrix.toLin'_apply',LinearMap.det_toLin']
    exact hz
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero hz'
  rw [Matrix.ker_mulVecLin_conjTranspose_mul_self,LinearMap.ker_eq_bot.mpr h] at hk
  exact lt_irrefl _ hk

def actualSubspaceProjector (K : Submodule ℂ W) : Matrix D D ℂ :=
  let P := actualBasisMatrix K
  P*(Pᴴ*P)⁻¹*Pᴴ

theorem actualSubspaceProjector_hermitian (K : Submodule ℂ W) :
    (actualSubspaceProjector K).IsHermitian := by
  simp only [Matrix.IsHermitian,actualSubspaceProjector,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_nonsing_inv,Matrix.mul_assoc]

theorem actualSubspaceProjector_on_basis (K : Submodule ℂ W) :
    actualSubspaceProjector K*actualBasisMatrix K=actualBasisMatrix K := by
  let P := actualBasisMatrix K
  have h := complexGram_invertible_of_injective P (actualBasisMatrix_inj K)
  change P*(Pᴴ*P)⁻¹*Pᴴ*P=P
  calc
    _ = P*((Pᴴ*P)⁻¹*(Pᴴ*P)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ h,Matrix.mul_one]

theorem actualSubspaceProjector_idempotent (K : Submodule ℂ W) :
    actualSubspaceProjector K*actualSubspaceProjector K=actualSubspaceProjector K := by
  conv_lhs =>
    arg 2
    unfold actualSubspaceProjector
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,actualSubspaceProjector_on_basis]
  rfl

theorem actualSubspaceProjector_fixes_iff (K : Submodule ℂ W) (v : W) :
    actualSubspaceProjector K*ᵥv=v ↔ v∈K := by
  let P := actualBasisMatrix K
  constructor
  · intro h
    have e : P*ᵥ((Pᴴ*P)⁻¹*ᵥ(Pᴴ*ᵥv))=v := by
      rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    rw [← e,actualBasisMatrix_mulVec]
    exact ((Module.finBasis ℂ K).equivFun.symm _).property
  · intro h
    let x := (Module.finBasis ℂ K).equivFun ⟨v,h⟩
    have e : P*ᵥx=v := by
      change actualBasisMatrix K*ᵥx=v
      rw [actualBasisMatrix_mulVec]
      exact congrArg Subtype.val ((Module.finBasis ℂ K).equivFun.symm_apply_apply ⟨v,h⟩)
    rw [← e,Matrix.mulVec_mulVec,actualSubspaceProjector_on_basis]

#print axioms actualSubspaceProjector_fixes_iff
#print axioms actualSubspaceProjector_hermitian
end
end LeanSuite.PPTSlot
