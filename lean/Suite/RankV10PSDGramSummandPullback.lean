import Suite.GlueV11Marginal

namespace PPTRank
open scoped Matrix ComplexOrder BigOperators

/-- A positive summand of a full-row Gram factor pulls back to a positive
matrix in the Gram coordinates. The proof uses the actual right inverse. -/
theorem psd_gram_summand_pullback_from_right_inverse
    {P K : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (C : Matrix K P ℂ) (R : Matrix P K ℂ) (hR : C*R=1)
    (Y Z : Matrix P P ℂ) (h : Y+Z=Cᴴ*C) (hy : Y.PosSemidef) (hz : Z.PosSemidef) :
    (Rᴴ*Y*R).PosSemidef ∧ Y=Cᴴ*(Rᴴ*Y*R)*C := by
  let N : Matrix P P ℂ := 1-R*C
  have hCN : C*N=0 := by
    dsimp only [N]
    rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,hR,Matrix.one_mul,sub_self]
  have hXN : (Cᴴ*C)*N=0 := by
    rw [Matrix.mul_assoc,hCN,Matrix.mul_zero]
  have hYN : Y*N=0 := by
    apply Matrix.ext
    intro i j
    have hx : (Y+Z) *ᵥ (fun k=>N k j)=0 := by
      rw [h]
      funext i
      exact congrFun (congrFun hXN i) j
    have hh := LeanSuite.GlueV10.psd_kernel_left hy hz (fun k=>N k j) hx
    exact congrFun hh i
  have hY : Y=Y*(R*C) := by
    change Y*(1-R*C)=0 at hYN
    rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hYN
  have hY' : Yᴴ=(Y*(R*C))ᴴ := congrArg (fun A : Matrix P P ℂ=>Aᴴ) hY
  have hSym : Yᴴ=Y := hy.isHermitian
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hSym] at hY'
  refine ⟨hy.conjTranspose_mul_mul_same R,?_⟩
  calc
    Y = Y*(R*C) := hY
    _ = ((Cᴴ*Rᴴ)*Y)*(R*C) := congrArg (fun A : Matrix P P ℂ=>A*(R*C)) hY'
    _ = Cᴴ*(Rᴴ*Y*R)*C := by simp only [Matrix.mul_assoc]

end PPTRank
#print axioms PPTRank.psd_gram_summand_pullback_from_right_inverse

