import Suite.PPTV15TensorMarginal
import Suite.PPTV15ProjectionMarginalBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R]
variable [DecidableEq A] [DecidableEq B]

theorem tensorProductMatrix_mul {D : Type} [Fintype D]
    (X Y : R→Matrix D D ℂ) :
    tensorProductMatrix X*tensorProductMatrix Y=tensorProductMatrix (fun r => X r*Y r) := by
  ext i j
  simp only [tensorProductMatrix,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r w => X r (i r) w*Y r w (j r))).symm

theorem tensorProductMatrix_conjTranspose {D : Type} (X : R→Matrix D D ℂ) :
    (tensorProductMatrix X)ᴴ=tensorProductMatrix (fun r => (X r)ᴴ) := by
  ext i j
  simp [tensorProductMatrix,Matrix.conjTranspose_apply,star_prod]

theorem tensorProductMatrix_pos {D : Type} [Fintype D] [DecidableEq D]
    (X : R→Matrix D D ℂ) (h : ∀ r, (X r).PosSemidef) :
    (tensorProductMatrix X).PosSemidef := by
  let F := fun r => (h r).sqrt
  have e : (fun r => (F r)ᴴ*F r)=X := by
    funext r
    rw [(show (F r)ᴴ=F r from (h r).posSemidef_sqrt.isHermitian)]
    simpa [F,pow_two] using (h r).sq_sqrt
  have ee : (tensorProductMatrix F)ᴴ*tensorProductMatrix F=tensorProductMatrix X := by
    rw [tensorProductMatrix_conjTranspose,tensorProductMatrix_mul,e]
  rw [← ee]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Actual positivity of the regrouped old tensor operator used in
the activation construction. No tensor-state assumption is imposed
on the vectors against which it is tested. -/
theorem partyTensorPower_pos (X : R→Matrix (A×B) (A×B) ℂ) (h : ∀ r, (X r).PosSemidef) :
    (partyTensorPower X).PosSemidef := by
  have e : partyTensorPower X=(tensorProductMatrix X).submatrix
      (fun p r => ((p.1 : R→A) r,(p.2 : R→B) r))
      (fun p r => (p.1 r,p.2 r)) := rfl
  rw [e]
  exact (tensorProductMatrix_pos X h).submatrix _

theorem bobMarginal_trace (X : Matrix (A×B) (A×B) ℂ) : (bobMarginal X).trace=X.trace := by
  simp only [bobMarginal,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Fintype.sum_prod_type]

#print axioms partyTensorPower_pos
#print axioms bobMarginal_trace
end
end LeanSuite.PPTSlot
