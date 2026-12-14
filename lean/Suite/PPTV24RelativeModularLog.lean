import Suite.PPTV24RelativeModularMatrix
import Suite.PPTV24SpectralLogCompression
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "Q" => Matrix (A×A) (A×A) ℂ

theorem hs_kronecker_action (L R X : M) :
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

theorem relative_modular_minus_log (ρ σ : M) (r : ρ.PosDef) (s : σ.PosDef) :
    spectralMatrixFunction (fun x => -Real.log x) (relativeModularMatrix ρ σ)
      (relativeModular_positive ρ σ r s).1 =
      (spectralMatrixFunction (fun x => -Real.log x) σ s.1⊗ₖ(1:M))+
        ((1:M)⊗ₖ(spectralMatrixFunction Real.log ρ r.1)ᵀ) := by
  let U : M := r.1.eigenvectorUnitary
  let V : M := s.1.eigenvectorUnitary
  let W : M := (Uᴴ)ᵀ
  let l := r.1.eigenvalues
  let m := s.1.eigenvalues
  have wH : Wᴴ=Uᵀ := by ext i j; simp [W,Matrix.conjTranspose_apply]
  have uU : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp r.1.eigenvectorUnitary.property
  have uU' : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp r.1.eigenvectorUnitary.property
  have vV : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp s.1.eigenvectorUnitary.property
  have vV' : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp s.1.eigenvectorUnitary.property
  have wW : W*Wᴴ=1 := by
    rw [wH]
    dsimp [W]
    rw [←Matrix.transpose_mul,uU,Matrix.transpose_one]
  have wW' : Wᴴ*W=1 := by
    rw [wH]
    dsimp [W]
    rw [←Matrix.transpose_mul,uU',Matrix.transpose_one]
  let T : Q := V⊗ₖW
  have tT : T*Tᴴ=1 := by
    dsimp [T]
    rw [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,vV,wW,Matrix.one_kronecker_one]
  have tT' : Tᴴ*T=1 := by
    dsimp [T]
    rw [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,vV',wW',Matrix.one_kronecker_one]
  let D (q : A×A) : ℝ := m q.1*(l q.2)⁻¹
  have rInv : (ρ⁻¹)ᵀ=W*Matrix.diagonal (fun i => (((l i)⁻¹:ℝ):ℂ))*Wᴴ := by
    have e := spectral_shift_inverse ρ r 0 le_rfl
    simp only [add_zero,Complex.ofReal_zero,zero_smul] at e
    rw [←e]
    unfold spectralMatrixFunction
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,wH,Matrix.mul_assoc]
    rfl
  have decomp : relativeModularMatrix ρ σ=T*Matrix.diagonal (Complex.ofReal∘D)*Tᴴ := by
    have h : Matrix.diagonal (Complex.ofReal∘D)=Matrix.diagonal (Complex.ofReal∘m)⊗ₖ
        Matrix.diagonal (fun i => (((l i)⁻¹:ℝ):ℂ)) := by
      rw [Matrix.diagonal_kronecker_diagonal]
      simp [D,Function.comp_def]
    unfold relativeModularMatrix
    rw [h,rInv]
    dsimp [T]
    rw [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul]
    exact congrArg (fun z : M => z⊗ₖ(W*Matrix.diagonal (fun i => (((l i)⁻¹:ℝ):ℂ))*Wᴴ)) s.1.spectral_theorem
  rw [spectralMatrixFunction_from_diagonalization _ _ _ T tT tT' D decomp]
  let E := Matrix.diagonal (fun i => ((-Real.log (m i):ℝ):ℂ))
  let F := Matrix.diagonal (fun i => ((Real.log (l i):ℝ):ℂ))
  have logdiag : Matrix.diagonal (Complex.ofReal∘(fun x : ℝ => -Real.log x)∘D)=
      E⊗ₖ(1:M)+(1:M)⊗ₖF := by
    rw [←Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal,Matrix.diagonal_kronecker_diagonal]
    ext p q
    by_cases e : p=q
    · subst q
      have m0 : m p.1≠0 := (s.eigenvalues_pos p.1).ne'
      have l0 : l p.2≠0 := (r.eigenvalues_pos p.2).ne'
      simp [E,F,D,Function.comp_def,Real.log_mul m0 (inv_ne_zero l0),Real.log_inv,neg_sub,sub_eq_add_neg,add_comm]
    · simp [E,F,Matrix.diagonal_apply,e]
  have leg : (spectralMatrixFunction Real.log ρ r.1)ᵀ=W*F*Wᴴ := by
    unfold spectralMatrixFunction
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,wH,Matrix.mul_assoc]
    rfl
  rw [logdiag,leg,Matrix.mul_add,Matrix.add_mul]
  dsimp [T]
  simp only [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,vV,wW]
  rfl

#print axioms relative_modular_minus_log
end
end LeanSuite.PPTSlot
