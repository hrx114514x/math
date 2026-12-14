import Suite.PPTV15ChoiPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A D B : Type} [Fintype R] [Fintype D] [DecidableEq R]

/-- Tensor power and Choi composition commute exactly after the
input-first regrouping. Thus the tensor of a verified m-link chain
again has m links before prepending the new completion. -/
theorem tensor_entryContract (C : R→Matrix (A×D) (A×D) ℂ)
    (X : R→Matrix (D×B) (D×B) ℂ) :
    partyTensorPower (fun r => entryContract (C r) (X r)) =
      entryContract (partyTensorPower C) (partyTensorPower X) := by
  ext p p'
  simp only [partyTensorPower,entryContract,Matrix.of_apply,← Finset.prod_mul_distrib]
  let f (r : R) (d d' : D) := C r (p.1 r,d) (p'.1 r,d')*X r (d,p.2 r) (d',p'.2 r)
  change (∏ r, ∑ d, ∑ d', f r d d') = ∑ d : R→D, ∑ d' : R→D, ∏ r, f r (d r) (d' r)
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact Fintype.prod_sum (fun r d' => f r (d r) d')

#print axioms tensor_entryContract
end
end LeanSuite.PPTSlot
