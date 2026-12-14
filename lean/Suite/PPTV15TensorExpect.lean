import Suite.PPTV15CompletionNorm
import Suite.PPTV15Replacement

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R]
local notation "D" => R→A
local notation "form" => LeanSuite.GlueV10.form

def tensorProductMatrix (X : R→Matrix A A ℂ) : Matrix D D ℂ :=
  Matrix.of fun s t => ∏ r, X r (s r) (t r)

theorem tensorProductMatrix_mulVec (X : R→Matrix A A ℂ) (v : R→A→ℂ) :
    tensorProductMatrix X*ᵥtensorProductVec v =
      tensorProductVec (fun r => X r *ᵥ v r) := by
  classical
  ext s
  simp only [Matrix.mulVec,dotProduct,tensorProductMatrix,tensorProductVec,Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r j => X r (s r) j*v r j)).symm

/-- Exact tensor multiplication of the actual quadratic marginals,
without a product-state assumption on X beyond the source's tensor
power of the old marginal matrix. -/
theorem tensorProductMatrix_form (X : R→Matrix A A ℂ) (u v : R→A→ℂ) :
    form (tensorProductMatrix X) (tensorProductVec u) (tensorProductVec v) =
      ∏ r, form (X r) (u r) (v r) := by
  classical
  rw [LeanSuite.GlueV10.form,tensorProductMatrix_mulVec]
  simp only [LeanSuite.GlueV10.form,dotProduct,Pi.star_apply,tensorProductVec,star_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r j => star (u r j)*(X r *ᵥ v r) j)).symm

theorem tensorProductMatrix_trace (X : R→Matrix A A ℂ) :
    (tensorProductMatrix X).trace = ∏ r, (X r).trace := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,tensorProductMatrix,Matrix.of_apply]
  exact (Fintype.prod_sum (fun r j => X r j j)).symm

#print axioms tensorProductMatrix_form
#print axioms tensorProductMatrix_trace
end
end LeanSuite.PPTSlot
