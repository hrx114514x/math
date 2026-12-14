import Suite.PPTV24ProbeTensorInvariants
import Suite.PPTV23HSBlock
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "Q" => Matrix (A×A) (A×A) ℂ

def hsVector (X : M) : A×A→ℂ := fun p => X p.1 p.2
def relativeModularMatrix (ρ σ : M) : Q := σ⊗ₖ((ρ⁻¹)ᵀ)

theorem hsVector_trace (X Y : M) : star (hsVector X) ⬝ᵥ hsVector Y=(Xᴴ*Y).trace := by
  simp only [dotProduct,hsVector,Pi.star_apply,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem relativeModular_action (ρ σ X : M) :
    relativeModularMatrix ρ σ *ᵥhsVector X=hsVector (σ*X*ρ⁻¹) := by
  ext p
  simp only [relativeModularMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.transpose_apply,hsVector,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change (σ p.1 l*ρ⁻¹ k p.2)*X l k=_
  ring

theorem probe_strict_kronecker {B : Type} [Fintype B] [DecidableEq B] (X : M) (Y : Matrix B B ℂ)
    (px : X.PosDef) (py : Y.PosDef) :
    (X⊗ₖY).PosDef := by
  apply probe_psd_nonsingular_posDef _ (kronecker_psd_explicit _ _ px.posSemidef py.posSemidef)
  rw [Matrix.det_kronecker]
  exact mul_ne_zero (pow_ne_zero _ (probe_posDef_det_ne _ px)) (pow_ne_zero _ (probe_posDef_det_ne _ py))

theorem probe_posDef_inv (X : M) (p : X.PosDef) : X⁻¹.PosDef := by
  apply probe_psd_nonsingular_posDef _ p.posSemidef.inv
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero (probe_posDef_det_ne _ p)

theorem relativeModular_positive (ρ σ : M) (r : ρ.PosDef) (s : σ.PosDef) :
    (relativeModularMatrix ρ σ).PosDef :=
  probe_strict_kronecker _ _ s (probe_posDef_inv _ r).transpose

#print axioms relativeModular_action
#print axioms relativeModular_positive
end
end LeanSuite.PPTSlot
