import Suite.PPTV24SpectralMatrixFunction
import Suite.PPTV24MatchedReferenceTraceSupport
import Suite.PPTV24ReferenceEntropyDeficit

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
set_option maxHeartbeats 2100000
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (R×A) (R×A) ℂ

def matchedReferenceProduct (X : C) : C :=
  marginalL X⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M))

theorem matched_reference_log_product (Y : Matrix R R ℂ) (hY : Y.IsHermitian)
    (hSigma : (Y⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M))).IsHermitian) :
    spectralMatrixFunction Real.log (Y⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M))) hSigma =
      spectralMatrixFunction (fun x=>Real.log (x/(Fintype.card A:ℝ))) Y hY⊗ₖ(1:M) := by
  let d : ℝ := Fintype.card A
  let U : Matrix R R ℂ := hY.eigenvectorUnitary
  let V := U⊗ₖ(1:M)
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.property
  have vv : V*Vᴴ=1 := reference_unitary_kronecker U uu
  have v'v : Vᴴ*V=1 := by
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one,←Matrix.mul_kronecker_mul,
      u'u,mul_one,Matrix.one_kronecker_one]
  let q : (R×A)→ℝ := fun p=>hY.eigenvalues p.1/d
  have e : Y⊗ₖ(((d⁻¹:ℝ):ℂ)•(1:M))=V*Matrix.diagonal (Complex.ofReal∘q)*Vᴴ := by
    have he := matched_spectral_kronecker_conjugation (B:=A) U
      (Complex.ofReal∘hY.eigenvalues) (((d⁻¹:ℝ):ℂ))
    have hySpec : Y=U*Matrix.diagonal (Complex.ofReal∘hY.eigenvalues)*Uᴴ := hY.spectral_theorem
    rw [←hySpec] at he
    simpa [V,q,Function.comp_def,div_eq_mul_inv] using he.symm
  change spectralMatrixFunction Real.log _ hSigma =
     spectralMatrixFunction (fun x=>Real.log (x/d)) Y hY⊗ₖ(1:M)
  rw [spectralMatrixFunction_from_diagonalization _ _ _ V vv v'v q e]
  have H := matched_spectral_kronecker_conjugation (B:=A) U
    (Complex.ofReal∘(fun x=>Real.log (x/d))∘hY.eigenvalues) 1
  simpa [V,q,Function.comp_def,spectralMatrixFunction] using H

theorem spectral_eigenvalue_sum_trace_real {D : Type} [Fintype D] [DecidableEq D]
    (Y : Matrix D D ℂ) (hY : Y.IsHermitian) :
    (∑ j,hY.eigenvalues j)=Y.trace.re := by
  let U : Matrix D D ℂ := hY.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.property
  have E := congrArg (fun X : Matrix D D ℂ=>X.trace.re) (spectralBasisProj_expansion Y hY)
  change Y.trace.re=(∑ j,(hY.eigenvalues j:ℂ)•spectralBasisProj U j).trace.re at E
  rw [Matrix.trace_sum,Complex.re_sum] at E
  simp only [Matrix.trace_smul,smul_eq_mul,spectralBasisProj_trace _ hU,mul_one,Complex.ofReal_re] at E
  exact E.symm

/-- Finite spectral trace expression for the actual matched reference
Y⊗I/d; the logarithm is extended by zero only at zero eigenvalues here. -/
def matchedReferenceUmegakiTrace (X : C) (hX : X.IsHermitian)
    (hSigma : (matchedReferenceProduct X).IsHermitian) : ℝ :=
  (X*spectralMatrixFunction Real.log X hX).trace.re -
    (X*spectralMatrixFunction Real.log (matchedReferenceProduct X) hSigma).trace.re

theorem matched_reference_Umegaki_trace_eq_deficit (X : C) (hX : X.PosSemidef)
    (xt : X.trace.re=1) (hSigma : (matchedReferenceProduct X).IsHermitian) :
    matchedReferenceUmegakiTrace X hX.1 hSigma = referenceEntropyDeficit X hX := by
  let Y := marginalL X
  let d : ℝ := Fintype.card A
  have hd : 0<d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  let hY : Y.IsHermitian := (spectral_ref_marginal_psd X hX).1
  have hL : spectralMatrixFunction Real.log (matchedReferenceProduct X) hSigma =
      spectralMatrixFunction (fun x=>Real.log (x/d)) Y hY⊗ₖ(1:M) :=
    matched_reference_log_product Y hY hSigma
  have ht := link_input_marginal_trace X
  have htY : Y.trace.re=1 := by
    rw [show Y=marginalL X from rfl,ht,xt]
  have hs := (spectral_eigenvalue_sum_trace_real Y hY).trans htY
  unfold matchedReferenceUmegakiTrace referenceEntropyDeficit
  rw [spectral_trace_against_function Real.log X hX.1,hL,
    Matrix.trace_mul_comm X (spectralMatrixFunction (fun x=>Real.log (x/d)) Y hY⊗ₖ(1:M)),
    matched_reference_trace_pullback]
  change (∑ j,hX.1.eigenvalues j*Real.log (hX.1.eigenvalues j)) -
      (spectralMatrixFunction (fun x=>Real.log (x/d)) Y hY * Y).trace.re =
    Real.log d+vonNeumannSpectral Y hY - vonNeumannSpectral X hX.1
  rw [Matrix.trace_mul_comm,spectral_trace_against_function,spectral_div_log_sum _ d hd,hs,one_mul]
  simp only [vonNeumannSpectral,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]
  ring

#print axioms matched_reference_log_product
#print axioms matched_reference_Umegaki_trace_eq_deficit
end
end LeanSuite.PPTSlot
