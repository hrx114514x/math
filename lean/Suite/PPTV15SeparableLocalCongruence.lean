import Suite.PPTV15SeparableConeAlgebra
import Suite.PPTV15CompressionPairTransfer

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
variable [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]

theorem productMatrix_mulVec_product {D E : Type} (P : Matrix D A ℂ) (Q : Matrix E B ℂ)
    (a : A→ℂ) (b : B→ℂ) :
    (P ⊗ₖ Q)*ᵥprodVec a b=prodVec (P*ᵥa) (Q*ᵥb) := by
  ext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,prodVec,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem localCongruence_rankOne {D : Type} (P : Matrix D A ℂ) (a : A→ℂ) :
    P*pairOuter a a*Pᴴ=pairOuter (P*ᵥa) (P*ᵥa) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,pairOuter,Matrix.mulVec,dotProduct,
    star_sum,star_mul',Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Product-separable Choi matrices stay separable under any fixed
local congruences, including the corner compression used to detect
non-entanglement-breaking block powers. -/
theorem productSeparable_localCongruences (P : Matrix D A ℂ) (Q : Matrix E B ℂ)
    (X : Matrix (A×B) (A×B) ℂ) (hX : productSeparable X) :
    productSeparable ((P ⊗ₖ Q)*X*(P ⊗ₖ Q)ᴴ) := by
  obtain ⟨n,a,b,w,hw,rfl⟩ := hX
  have hh := productSeparable_of_finite_sum (I:=Fin n) (fun i => P*ᵥa i) (fun i => Q*ᵥb i) w hw
  have e : ((P ⊗ₖ Q)*(∑ i,(w i:ℂ)•pairOuter (prodVec (a i) (b i)) (prodVec (a i) (b i)))*(P ⊗ₖ Q)ᴴ) =
      ∑ i,(w i:ℂ)•pairOuter (prodVec (P*ᵥa i) (Q*ᵥb i)) (prodVec (P*ᵥa i) (Q*ᵥb i)) := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul,Matrix.smul_mul,localCongruence_rankOne,productMatrix_mulVec_product]
  rw [e]
  exact hh

#print axioms productSeparable_localCongruences
end
end LeanSuite.PPTSlot
