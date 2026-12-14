import Suite.PPTV15TensorPSD
import Suite.PPTV15OrdinaryProjection

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R]
local notation "D" => (R→A)
local notation "Y" => (R→B)
local notation "W" => Matrix (A×B) (A×B) ℂ

def regroupIndices : (D×Y) ≃ (R→A×B) :=
  { toFun := fun p r => (p.1 r,p.2 r)
    invFun := fun z => (fun r => (z r).1,fun r => (z r).2)
    left_inv := fun _ => rfl
    right_inv := fun z => funext (fun _ => rfl) }

theorem partyTensorPower_mul (X Z : R→W) :
    partyTensorPower X*partyTensorPower Z=partyTensorPower (fun r => X r*Z r) := by
  ext i j
  have e : (partyTensorPower X*partyTensorPower Z) i j =
      (tensorProductMatrix X*tensorProductMatrix Z) (regroupIndices i) (regroupIndices j) := by
    simp only [Matrix.mul_apply]
    apply Fintype.sum_equiv regroupIndices
    intro p
    rfl
  rw [e,tensorProductMatrix_mul]
  rfl

theorem partyTensorPower_trace (X : R→W) :
    (partyTensorPower X).trace=∏ r, (X r).trace := by
  rw [← tensorProductMatrix_trace X]
  simp only [Matrix.trace,Matrix.diag_apply]
  apply Fintype.sum_equiv regroupIndices
  intro p
  rfl

theorem kronecker_of_tensor_eq_partyTensor (P : R→Matrix A A ℂ) (Q : R→Matrix B B ℂ) :
    tensorProductMatrix P ⊗ₖ tensorProductMatrix Q = partyTensorPower (fun r => P r ⊗ₖ Q r) := by
  ext i j
  simp only [tensorProductMatrix,partyTensorPower,Matrix.kroneckerMap_apply,Matrix.kronecker_apply,
    Matrix.of_apply,Finset.prod_mul_distrib]

/-- The paired-subspace expectation of product projectors on a
regrouped tensor power is precisely the product of old expectations. -/
theorem tensor_pair_trace (X : R→W) (P : R→Matrix A A ℂ) (Q : R→Matrix B B ℂ) :
    (((tensorProductMatrix P) ⊗ₖ tensorProductMatrix Q)*partyTensorPower X).trace =
      ∏ r, (((P r) ⊗ₖ (Q r))*X r).trace := by
  rw [kronecker_of_tensor_eq_partyTensor,partyTensorPower_mul,partyTensorPower_trace]

#print axioms tensor_pair_trace
end
end LeanSuite.PPTSlot
