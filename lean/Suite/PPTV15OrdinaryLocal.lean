import Suite.PPTV15PairedContraction
import Suite.PPTV15PSDTraceNorm
import Suite.PPTV15ProjectionMarginalBound
import Suite.PPTV15ProjectorSupport

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" => Matrix (A×B) (A×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

def factorInclusion (a : A→ℂ) : Matrix (A×B) B ℂ :=
  Matrix.of fun p b => if p.2=b then a p.1 else 0

theorem factorInclusion_mulVec (a : A→ℂ) (b : B→ℂ) :
    factorInclusion a*ᵥb=(fun ij : A×B => a ij.1*b ij.2) := by
  ext ⟨i,j⟩
  simp only [factorInclusion,Matrix.mulVec,dotProduct,Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h; simp [Ne.symm h]
  · simp

theorem factorInclusion_col (a : A→ℂ) (j : B) :
    (fun ij => factorInclusion a ij j)=LeanSuite.GlueV10.leftSlice j*ᵥa := by
  ext ⟨i,j'⟩
  rw [LeanSuite.GlueV10.leftSlice_product]
  by_cases h : j'=j <;> simp [factorInclusion,h,Pi.single_apply]

theorem fixed_alpha_product_bound (X : M) (hX : X.PosSemidef) (a : A→ℂ) (b : B→ℂ) :
    (form X (fun ij : A×B => a ij.1*b ij.2) (fun ij : A×B => a ij.1*b ij.2)).re ≤
      (form (bobMarginal X) a a).re * quadSize b := by
  let E := factorInclusion (B:=B) a
  have e := LeanSuite.GlueV10.pullback_form X E b
  rw [factorInclusion_mulVec] at e
  rw [← e]
  have h := psd_quad_le_trace_mul_norm (Eᴴ*X*E) (hX.conjTranspose_mul_mul_same E) b
  rw [trace_compression_exact] at h
  change (∑ j : B, (form X (fun ij => factorInclusion a ij j) (fun ij => factorInclusion a ij j)).re) * _ ≥ _ at h
  simp_rw [factorInclusion_col] at h
  have eq := congrArg Complex.re (LeanSuite.GlueV10.marginalL_form X a)
  rw [bobMarginal_eq_marginalL,eq,Complex.re_sum]
  exact h

theorem rankOne_trace_form (X : M) (z : A×B→ℂ) :
    (pairOuter z z * X).trace=form X z z := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,pairOuter,LeanSuite.GlueV10.form,
    dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem kronecker_projector_fixed (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (a : A→ℂ) (b : B→ℂ)
    (ha : P*ᵥa=a) (hb : Q*ᵥb=b) :
    (P ⊗ₖ Q)*ᵥ(fun ij : A×B => a ij.1*b ij.2)=(fun ij : A×B => a ij.1*b ij.2) := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.kroneckerMap_apply]
  calc
    _ = ∑ x : A, ∑ y : B, (P i x*a x)*(Q j y*b y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (P*ᵥa) i*(Q*ᵥb) j := by
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by rw [ha,hb]

/-- Actual local marked-vector cost controlled by the old subspace
pair expectation, with a finite factor fixed by the chosen vector. -/
theorem marked_product_local_bound (X : M) (hX : X.PosSemidef)
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P*P=P) (hQQ : Q*Q=Q) (a : A→ℂ) (b : B→ℂ)
    (ha : P*ᵥa=a) (hb : Q*ᵥb=b) :
    (form X (fun ij : A×B => a ij.1*b ij.2) (fun ij : A×B => a ij.1*b ij.2)).re ≤
      entryMass (pairOuter (fun ij : A×B => a ij.1*b ij.2) (fun ij : A×B => a ij.1*b ij.2)) *
        ((P ⊗ₖ Q)*X).trace.re := by
  let z : A×B→ℂ := fun ij => a ij.1*b ij.2
  let E := P ⊗ₖ Q
  have eH : E.IsHermitian := by
    change (P ⊗ₖ Q)ᴴ=P ⊗ₖ Q
    rw [kronecker_conjTranspose_explicit,(show Pᴴ=P from hP),(show Qᴴ=Q from hQ)]
  have eE : E*E=E := by
    change (P ⊗ₖ Q)*(P ⊗ₖ Q)=P ⊗ₖ Q
    rw [← Matrix.mul_kronecker_mul,hPP,hQQ]
  have eZ : E*ᵥz=z := kronecker_projector_fixed P Q a b ha hb
  rw [← rankOne_trace_form]
  exact trace_le_supported_entryMass E (pairOuter z z) X eH eE
    (pairOuter_conjTranspose z z) (pairOuter_supported E eH z z eZ eZ) hX _ le_rfl

#print axioms fixed_alpha_product_bound
#print axioms marked_product_local_bound
end
end LeanSuite.PPTSlot
