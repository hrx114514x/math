import Suite.PPTV15WitnessProducts
import Suite.PPTV15OrdinaryLocal

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
local notation "M" => Matrix (A×B) (A×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

def prodVec (a : A→ℂ) (b : B→ℂ) : A×B→ℂ := fun ij => a ij.1*b ij.2

def productSeparable (X : M) : Prop :=
  ∃ n : ℕ, ∃ a : Fin n→A→ℂ, ∃ b : Fin n→B→ℂ, ∃ w : Fin n→ℝ,
    (∀ j, 0≤w j) ∧ X=∑ j,(w j:ℂ)•pairOuter (prodVec (a j) (b j)) (prodVec (a j) (b j))

theorem trace_product_rankOne (X : M) (z : A×B→ℂ) :
    (X*pairOuter z z).trace=form X z z := by
  rw [Matrix.trace_mul_comm,rankOne_trace_form]

theorem kronecker_prodVec (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (a : A→ℂ) (b : B→ℂ) :
    (P ⊗ₖ Q)*ᵥprodVec a b=prodVec (P*ᵥa) (Q*ᵥb) := by
  ext ⟨i,j⟩
  simp only [prodVec,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem kronecker_product_form (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (a : A→ℂ) (b : B→ℂ) :
    form (P ⊗ₖ Q) (prodVec a b) (prodVec a b)=form P a a * form Q b b := by
  change star (prodVec a b) ⬝ᵥ ((P ⊗ₖ Q)*ᵥprodVec a b)=_
  rw [kronecker_prodVec]
  simp only [LeanSuite.GlueV10.form,dotProduct,prodVec,Pi.star_apply,star_mul',Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The actual matrix witness inequality extends from all pure
product test vectors to the original cone of finite nonnegative
product mixtures, and hence rules out separability when violated. -/
theorem matrix_separable_witness_from_product
    (P : I→Matrix A A ℂ) (Q : I→Matrix B B ℂ) (α : A→ℂ) (c : ℝ)
    (h : ∀ (a : A→ℂ) (b : B→ℂ),
      c*(form ((pairOuter α α) ⊗ₖ (1:Matrix B B ℂ)) (prodVec a b) (prodVec a b)).re ≤
        ∑ i,(form (P i ⊗ₖ Q i) (prodVec a b) (prodVec a b)).re)
    (X : M) (hX : productSeparable X) :
    c*(((pairOuter α α) ⊗ₖ (1:Matrix B B ℂ))*X).trace.re ≤
      ∑ i,(((P i) ⊗ₖ (Q i))*X).trace.re := by
  obtain ⟨n,a,b,w,hw,rfl⟩ := hX
  have e (M₀ : M) :
      (M₀*(∑ j,(w j:ℂ)•pairOuter (prodVec (a j) (b j)) (prodVec (a j) (b j)))).trace.re =
      ∑ j,w j*(form M₀ (prodVec (a j) (b j)) (prodVec (a j) (b j))).re := by
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,
      smul_eq_mul,trace_product_rankOne,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [e,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h (a j) (b j)) (hw j)

#print axioms matrix_separable_witness_from_product
end
end LeanSuite.PPTSlot
