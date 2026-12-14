import Suite.PPTV24RelativeModularLog
import Suite.PPTV24RelativeModularQuadratic

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 1400000
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "Q" => Matrix (A×A) (A×A) ℂ

theorem spectralMatrixFunction_negative (f : ℝ→ℝ) (X : M) (h : X.IsHermitian) :
    spectralMatrixFunction (fun x=>-f x) X h= -spectralMatrixFunction f X h := by
  unfold spectralMatrixFunction
  have E : Matrix.diagonal (Complex.ofReal∘(fun x=>-f x)∘h.eigenvalues)=
      -Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues) := by
    ext a b
    by_cases z : a=b
    · subst b
      simp [Function.comp_def]
    · simp [Function.comp_def,Matrix.diagonal_apply,z]
  dsimp only
  rw [E,Matrix.mul_neg,Matrix.neg_mul]

theorem relative_modular_exact_Umegaki_quadratic (ρ σ : M) (r : ρ.PosDef) (s : σ.PosDef) :
    let S := r.posSemidef.sqrt
    (star (hsVector S) ⬝ᵥ
      (spectralMatrixFunction (fun x=>-Real.log x) (relativeModularMatrix ρ σ)
        (relativeModular_positive ρ σ r s).1 *ᵥ hsVector S)).re =
      spectralUmegakiFinite ρ σ r.1 s.1 := by
  let S := r.posSemidef.sqrt
  have hh : Sᴴ=S := r.posSemidef.posSemidef_sqrt.isHermitian
  have hs : S*S=ρ := r.posSemidef.sqrt_mul_self
  have h₁ : Sᴴ*S=ρ := by rwa [hh]
  have h₂ : S*Sᴴ=ρ := by rwa [hh]
  let K := spectralMatrixFunction Real.log σ s.1
  let L := spectralMatrixFunction Real.log ρ r.1
  have ht : (-K)⊗ₖ(1:M) = -(K⊗ₖ(1:M)) := by
    ext p q
    simp [Matrix.kronecker_apply,Matrix.neg_apply]
  have E : spectralMatrixFunction (fun x=>-Real.log x) (relativeModularMatrix ρ σ)
      (relativeModular_positive ρ σ r s).1 =
      (1:M)⊗ₖLᵀ-K⊗ₖ(1:M) := by
    rw [relative_modular_minus_log ρ σ r s,spectralMatrixFunction_negative]
    change (-K)⊗ₖ(1:M)+(1:M)⊗ₖLᵀ=(1:M)⊗ₖLᵀ-K⊗ₖ(1:M)
    rw [ht,add_comm,sub_eq_add_neg]
  change (star (hsVector S) ⬝ᵥ
      (spectralMatrixFunction (fun x=>-Real.log x) (relativeModularMatrix ρ σ)
      (relativeModular_positive ρ σ r s).1 *ᵥ hsVector S)).re=_
  rw [E]
  exact modular_two_kronecker_quadratic ρ σ S r.1 s.1 h₁ h₂

#print axioms relative_modular_exact_Umegaki_quadratic
end
end LeanSuite.PPTSlot
