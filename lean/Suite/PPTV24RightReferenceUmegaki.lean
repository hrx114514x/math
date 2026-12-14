import Suite.PPTV24RelativeModularQuadratic
import Suite.PPTV22LinkMarginals

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalR)
noncomputable section
set_option maxHeartbeats 1800000
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem right_reference_trace_pullback (X : Matrix (A×B) (A×B) ℂ) (F : Matrix B B ℂ) :
    (((1 : Matrix A A ℂ)⊗ₖ F)*X).trace=(F*marginalR X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,marginalR,Finset.mul_sum]
  have eq (a : A) (b : B) (d : B) :
      (∑ c : A,(if a=c then 1 else 0)*F b d*X (c,d) (a,b))=F b d*X (a,d) (a,b) := by
    classical
    simp [mul_ite,ite_mul,Finset.sum_ite_eq]
  have R (a : A) (b : B) :
      (∑ c : A,∑ d : B,(if a=c then 1 else 0)*F b d*X (c,d) (a,b))=
      ∑ d : B,F b d*X (a,d) (a,b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun d _=>eq a b d)
  simp_rw [R]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _=>Finset.sum_comm)

theorem spectralMatrixFunction_one_kronecker (f : ℝ→ℝ) (Y : Matrix B B ℂ)
    (hY : Y.IsHermitian) (hZ : ((1:Matrix A A ℂ)⊗ₖY).IsHermitian) :
    spectralMatrixFunction f ((1:Matrix A A ℂ)⊗ₖY) hZ =
      (1:Matrix A A ℂ)⊗ₖspectralMatrixFunction f Y hY := by
  let U : Matrix B B ℂ := hY.eigenvectorUnitary
  let V := (1:Matrix A A ℂ)⊗ₖU
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.property
  have vv : V*Vᴴ=1 := by
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one,
      ←Matrix.mul_kronecker_mul,mul_one,uu,Matrix.one_kronecker_one]
  have v'v : Vᴴ*V=1 := by
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one,
      ←Matrix.mul_kronecker_mul,one_mul,u'u,Matrix.one_kronecker_one]
  have diagRepeat (e : B→ℂ) : Matrix.diagonal (fun p : A×B=>e p.2)=
      (1:Matrix A A ℂ)⊗ₖMatrix.diagonal e := by
    rw [←Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul]
  let q : (A×B)→ℝ := fun p=>hY.eigenvalues p.2
  have e : (1:Matrix A A ℂ)⊗ₖY=V*Matrix.diagonal (Complex.ofReal∘q)*Vᴴ := by
    rw [show Matrix.diagonal (Complex.ofReal∘q)=Matrix.diagonal (fun p : A×B=>(hY.eigenvalues p.2:ℂ)) by rfl,
      diagRepeat (fun i : B=>(hY.eigenvalues i:ℂ))]
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one,
      ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,mul_one]
    exact congrArg (fun z : Matrix B B ℂ=>(1:Matrix A A ℂ)⊗ₖz) hY.spectral_theorem
  rw [spectralMatrixFunction_from_diagonalization f _ hZ V vv v'v q e]
  have ed : Matrix.diagonal (Complex.ofReal∘f∘q)=
      Matrix.diagonal (fun p : A×B=>(f (hY.eigenvalues p.2):ℂ)) := rfl
  rw [ed,diagRepeat (fun i : B=>(f (hY.eigenvalues i):ℂ))]
  dsimp [V,spectralMatrixFunction]
  rw [kronecker_conjTranspose_explicit,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,mul_one]
  rfl

theorem spectralUmegaki_right_marginal_entropy (X : Matrix (A×B) (A×B) ℂ)
    (hX : X.IsHermitian) (hR : (marginalR X).IsHermitian)
    (hRef : ((1:Matrix A A ℂ)⊗ₖmarginalR X).IsHermitian) :
    spectralUmegakiFinite X ((1:Matrix A A ℂ)⊗ₖmarginalR X) hX hRef =
      vonNeumannSpectral (marginalR X) hR-vonNeumannSpectral X hX := by
  unfold spectralUmegakiFinite
  rw [spectral_trace_against_function, spectralMatrixFunction_one_kronecker Real.log _ hR hRef,
    Matrix.trace_mul_comm X _,right_reference_trace_pullback,Matrix.trace_mul_comm,
    spectral_trace_against_function]
  simp only [vonNeumannSpectral,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]
  ring

#print axioms right_reference_trace_pullback
#print axioms spectralUmegaki_right_marginal_entropy
end
end LeanSuite.PPTSlot
