import Suite.PPTV22LinkMarginals
import Suite.PPTV24SpectralEntropy

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
set_option maxHeartbeats 1500000
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The actual reference expectation can be evaluated on the literal
partial trace, not on a separately assumed classical marginal. -/
theorem matched_reference_trace_pullback (X : Matrix (A×B) (A×B) ℂ)
    (F : Matrix A A ℂ) :
    ((F⊗ₖ(1 : Matrix B B ℂ))*X).trace=(F*marginalL X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,marginalL,Finset.mul_sum]
  have eq (a : A) (b : B) (c : A) :
      (∑ d : B,F a c*(if b=d then 1 else 0)*X (c,d) (a,b))=F a c*X (c,b) (a,b) := by
    classical
    simp [mul_ite,ite_mul,Finset.sum_ite_eq]
  simp_rw [eq]
  exact Finset.sum_congr rfl (fun a _=>Finset.sum_comm)

theorem spectral_div_log_sum {I : Type} [Fintype I] (eig : I→ℝ) (d : ℝ) (hd : 0<d) :
    (∑ i, eig i*Real.log (eig i/d))=
      (∑ i, eig i*Real.log (eig i)) -(∑ i,eig i)*Real.log d := by
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : eig i=0
  · simp [h]
  · rw [Real.log_div h hd.ne']; ring

theorem reference_unitary_kronecker_adjoint (U : Matrix A A ℂ) :
    (U⊗ₖ(1:Matrix B B ℂ))ᴴ=Uᴴ⊗ₖ(1:Matrix B B ℂ) := by
  rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one]

theorem reference_unitary_kronecker (U : Matrix A A ℂ) (h : U*Uᴴ=1) :
    (U⊗ₖ(1:Matrix B B ℂ))*(U⊗ₖ(1:Matrix B B ℂ))ᴴ=1 := by
  rw [reference_unitary_kronecker_adjoint,←Matrix.mul_kronecker_mul,h,mul_one,Matrix.one_kronecker_one]

theorem matched_spectral_kronecker_conjugation (U : Matrix A A ℂ) (f : A→ℂ) (c : ℂ) :
    (U⊗ₖ(1:Matrix B B ℂ))*Matrix.diagonal (fun p : A×B => f p.1*c)*
        (U⊗ₖ(1:Matrix B B ℂ))ᴴ =
      (U*Matrix.diagonal f*Uᴴ)⊗ₖ(c•(1:Matrix B B ℂ)) := by
  have hD : Matrix.diagonal (fun p : A×B => f p.1*c)=
      Matrix.diagonal f⊗ₖ(c•(1:Matrix B B ℂ)) := by
    ext p q
    by_cases h₁ : p.1=q.1 <;> by_cases h₂ : p.2=q.2
    · have he := Prod.ext h₁ h₂
      subst q
      simp [Matrix.kronecker_apply,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.one_apply]
    · simp [Matrix.kronecker_apply,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.one_apply,
        h₁,h₂,Prod.ext_iff]
    · simp [Matrix.kronecker_apply,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.one_apply,
        h₁,h₂,Prod.ext_iff]
    · simp [Matrix.kronecker_apply,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.one_apply,
        h₁,h₂,Prod.ext_iff]
  rw [hD,reference_unitary_kronecker_adjoint,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    one_mul,mul_one]

#print axioms matched_spectral_kronecker_conjugation
#print axioms matched_reference_trace_pullback
#print axioms spectral_div_log_sum
end
end LeanSuite.PPTSlot
