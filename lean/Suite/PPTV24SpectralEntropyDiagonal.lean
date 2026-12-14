import Suite.PPTV24SpectralEntropyConcavity
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

theorem real_diagonal_base_expansion (x : A→ℝ) :
    Matrix.diagonal (Complex.ofReal∘x)=∑ j,(x j:ℂ)•(basisDiagProj j : M) := by
  ext i j
  by_cases e : i=j
  · subst j
    simp [basisDiagProj,Matrix.sum_apply,Matrix.smul_apply,Pi.single_apply,
      mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',smul_eq_mul]
  · simp [basisDiagProj,Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply,e]

theorem spectral_entropy_of_unitary_diagonal (X : M) (hx : X.PosSemidef)
    (U : M) (uu : U*Uᴴ=1) (u'u : Uᴴ*U=1) (x : A→ℝ) (x0 : ∀ i,0≤x i)
    (eq : X=U*Matrix.diagonal (Complex.ofReal∘x)*Uᴴ) :
    vonNeumannSpectral X hx.1=∑ i,Real.negMulLog (x i) := by
  apply le_antisymm
  · have d : Uᴴ*X*U=Matrix.diagonal (Complex.ofReal∘x) := by
      rw [eq,←Matrix.mul_assoc Uᴴ (U*_) Uᴴ,←Matrix.mul_assoc Uᴴ U,
        u'u,one_mul,Matrix.mul_assoc _ Uᴴ U,u'u,mul_one]
    have e := spectral_entropy_le_diagonal X hx U uu u'u
    rw [d] at e
    simpa using e
  · let V : M := hx.1.eigenvectorUnitary
    have vv : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hx.1.eigenvectorUnitary.property
    have v'v : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hx.1.eigenvectorUnitary.property
    let Q (j : A) : M := Vᴴ*spectralBasisProj U j*V
    let P (i j : A) : ℝ := (Q j i i).re
    have qp (j : A) : (Q j).PosSemidef := (spectralBasisProj_psd U j).conjTranspose_mul_mul_same V
    have rows (i : A) : ∑ j,P i j=1 := by
      have e : (∑ j,Q j)=(1:M) := by
        unfold Q
        rw [←Finset.sum_mul,←Finset.mul_sum,spectralBasisProj_sum _ uu,mul_one,v'v]
      simpa [Matrix.sum_apply,P,Q,Complex.re_sum] using congrArg (fun Z : M => (Z i i).re) e
    have cols (j : A) : ∑ i,P i j=1 := by
      have e : (Q j).trace=1 := by
        unfold Q
        rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,vv,one_mul,spectralBasisProj_trace _ u'u]
      simpa [Matrix.trace,Matrix.diag_apply,P,Complex.re_sum] using congrArg Complex.re e
    have e : Matrix.diagonal (Complex.ofReal∘hx.1.eigenvalues)=∑ j,(x j:ℂ)•Q j := by
      rw [←spectral_own_diagonal X hx.1]
      change Vᴴ*X*V=_
      conv_lhs => rw [eq,real_diagonal_base_expansion]
      simp only [Q,spectralBasisProj]
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    have r (i : A) : hx.1.eigenvalues i=∑ j,P i j*x j := by
      have j := congrArg (fun Z : M => (Z i i).re) e
      simpa [P,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.re_sum,
        Complex.mul_re,mul_comm] using j
    exact spectral_entropy_stochastic P _ _ (fun i j => spectralDiag_psd _ (qp j) i) rows cols x0 r

#print axioms spectral_entropy_of_unitary_diagonal
end
end LeanSuite.PPTSlot
