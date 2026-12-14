import Suite.PPTV24RelativeModularMatrix
import Suite.PPTV24SpectralMatrixFunction

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 1500000
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "Q" => Matrix (A×A) (A×A) ℂ

def spectralUmegakiFinite (ρ σ : M) (r : ρ.IsHermitian) (s : σ.IsHermitian) : ℝ :=
  (ρ*spectralMatrixFunction Real.log ρ r).trace.re -
    (ρ*spectralMatrixFunction Real.log σ s).trace.re

theorem two_sided_HS_quadratic_trace (ρ σ S : M) (r : ρ.IsHermitian) (s : σ.IsHermitian)
    (hs₁ : Sᴴ*S=ρ) (hs₂ : S*Sᴴ=ρ) :
    (Sᴴ*(S*spectralMatrixFunction Real.log ρ r -
      spectralMatrixFunction Real.log σ s*S)).trace.re=spectralUmegakiFinite ρ σ r s := by
  let L := spectralMatrixFunction Real.log ρ r
  let K := spectralMatrixFunction Real.log σ s
  change (Sᴴ*(S*L-K*S)).trace.re=(ρ*L).trace.re-(ρ*K).trace.re
  have H₁ : Sᴴ*(S*L)=ρ*L := by rw [←Matrix.mul_assoc,hs₁]
  have H₂ : (Sᴴ*(K*S)).trace=(ρ*K).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm (Sᴴ*K) S,←Matrix.mul_assoc,hs₂]
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,H₁,H₂]

theorem hs_kronecker_mulVec_general (L R X : M) :
    (L⊗ₖRᵀ)*ᵥhsVector X=hsVector (L*X*R) := by
  ext p
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.transpose_apply,hsVector,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change (L p.1 l*R k p.2)*X l k=_
  ring

/-- Finite Hilbert–Schmidt quadratic identity once the two actual
operator-log tensor terms are expressed. The supplied factor is the
actual positive square root in the modular/Petz application. -/
theorem modular_two_kronecker_quadratic (ρ σ S : M) (r : ρ.IsHermitian) (s : σ.IsHermitian)
    (hs₁ : Sᴴ*S=ρ) (hs₂ : S*Sᴴ=ρ) :
    (star (hsVector S) ⬝ᵥ
      (((1:M)⊗ₖ(spectralMatrixFunction Real.log ρ r)ᵀ -
        spectralMatrixFunction Real.log σ s⊗ₖ(1:M))*ᵥhsVector S)).re =
      spectralUmegakiFinite ρ σ r s := by
  let L := spectralMatrixFunction Real.log ρ r
  let K := spectralMatrixFunction Real.log σ s
  change (star (hsVector S) ⬝ᵥ (((1:M)⊗ₖLᵀ - K⊗ₖ(1:M))*ᵥhsVector S)).re=_
  have hLS : ((1:M)⊗ₖLᵀ)*ᵥhsVector S=hsVector (S*L) := by
    rw [hs_kronecker_mulVec_general,one_mul]
  have hKS : (K⊗ₖ(1:M))*ᵥhsVector S=hsVector (K*S) := by
    simpa using hs_kronecker_mulVec_general K (1:M) S
  rw [Matrix.sub_mulVec,hLS,hKS]
  have E : hsVector (S*L)-hsVector (K*S)=hsVector (S*L-K*S) := by
    ext p
    simp [hsVector]
  rw [E,hsVector_trace]
  exact two_sided_HS_quadratic_trace ρ σ S r s hs₁ hs₂

#print axioms modular_two_kronecker_quadratic
end
end LeanSuite.PPTSlot
