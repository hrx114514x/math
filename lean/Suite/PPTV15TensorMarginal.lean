import Suite.PPTV15TensorExpect
import Suite.PPTV15ContractionTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R]
local notation "D" => R→A
local notation "Y" => R→B
local notation "form" => LeanSuite.GlueV10.form

def partyTensorPower (X : R→Matrix (A×B) (A×B) ℂ) : Matrix (D×Y) (D×Y) ℂ :=
  Matrix.of fun p q => ∏ r, X r (p.1 r,p.2 r) (q.1 r,q.2 r)

theorem partyTensor_marginal (X : R→Matrix (A×B) (A×B) ℂ) :
    bobMarginal (partyTensorPower X)=tensorProductMatrix (fun r => bobMarginal (X r)) := by
  ext p q
  simp only [partyTensorPower,bobMarginal,tensorProductMatrix,Matrix.of_apply]
  exact (Fintype.prod_sum (fun r b => X r (p r,b) (q r,b))).symm

/-- Source's exact old marginal expectation after regrouped tensor
product across parties, including arbitrary distinct local matrices. -/
theorem partyTensor_marginal_form (X : R→Matrix (A×B) (A×B) ℂ) (v : R→A→ℂ) :
    form (bobMarginal (partyTensorPower X)) (tensorProductVec v) (tensorProductVec v) =
      ∏ r, form (bobMarginal (X r)) (v r) (v r) := by
  rw [partyTensor_marginal,tensorProductMatrix_form]

#print axioms partyTensor_marginal_form
end
end LeanSuite.PPTSlot
