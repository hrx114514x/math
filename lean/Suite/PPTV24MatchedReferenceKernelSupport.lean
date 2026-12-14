import Suite.PPTV24MatchedReferenceTraceSupport

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
set_option maxHeartbeats 2300000
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (R×A) (R×A) ℂ

def referenceSliceEmbed (v : R→ℂ) (b : A) : R×A→ℂ :=
  fun p => if p.2=b then v p.1 else 0

theorem matched_reference_product_mulVec (Y : Matrix R R ℂ) (c : ℂ)
    (w : R×A→ℂ) (a : R) (b : A) :
    ((Y⊗ₖ(c•(1:M)))*ᵥw) (a,b)=c*(Y*ᵥ(fun i=>w (i,b))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have E : (∑ j : A, Y a i*(c*(if b=j then 1 else 0))*w (i,j)) =
      Y a i*c*w (i,b) := by
    simp [mul_ite,ite_mul,Finset.sum_ite_eq]
  rw [E]
  ring

theorem reference_slice_quadratic (X : C) (v : R→ℂ) (b : A) :
    star (referenceSliceEmbed v b) ⬝ᵥ X *ᵥ referenceSliceEmbed v b =
      ∑ i : R,∑ j : R,star (v i)*X (i,b) (j,b)*v j := by
  classical
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, referenceSliceEmbed,Pi.star_apply]
  have H (i : R) (a : A) (j : R) :
      (∑ c : A,X (i,a) (j,c)*(if c=b then v j else 0))=X (i,a) (j,b)*v j := by
    simp [mul_ite,Finset.sum_ite_eq]
  simp_rw [H]
  apply Finset.sum_congr rfl
  intro i _
  have E (a : A) :
      star (if a=b then v i else 0)*(∑ j : R,X (i,a) (j,b)*v j)=
        if a=b then star (v i)*(∑ j : R,X (i,b) (j,b)*v j) else 0 := by
    by_cases h : a=b <;> simp [h]
  simp_rw [E]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ b),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem reference_slice_quadratics_sum (X : C) (v : R→ℂ) :
    (∑ b,star (referenceSliceEmbed v b) ⬝ᵥ X *ᵥ referenceSliceEmbed v b) =
      star v ⬝ᵥ (marginalL X) *ᵥ v := by
  simp_rw [reference_slice_quadratic]
  simp only [dotProduct,Matrix.mulVec,marginalL,Pi.star_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- If a vector is in the kernel of the true reference marginal, every
tensor slice of it is in the kernel of the true joint PSD matrix. -/
theorem matched_reference_kernel_slice (X : C) (hX : X.PosSemidef) (v : R→ℂ)
    (hv : (marginalL X)*ᵥv=0) (b : A) :
    X*ᵥreferenceSliceEmbed v b=0 := by
  classical
  let q (a : A) := star (referenceSliceEmbed v a) ⬝ᵥ X *ᵥ referenceSliceEmbed v a
  have hq (a : A) : 0≤q a := hX.2 _
  have hSum : (∑ a,q a)=0 := by
    change (∑ a,star (referenceSliceEmbed v a) ⬝ᵥ X *ᵥ referenceSliceEmbed v a)=0
    rw [reference_slice_quadratics_sum,hv,dotProduct_zero]
  have hr : (∑ a,(q a).re)=0 := by
    rw [←Complex.re_sum,hSum,Complex.zero_re]
  have hR : (q b).re≤0 := by
    rw [←hr]
    exact Finset.single_le_sum (fun a _=>(Complex.le_def.mp (hq a)).1) (Finset.mem_univ b)
  have hqz : q b=0 := by
    apply Complex.ext
    · simp only [Complex.zero_re]
      exact le_antisymm hR (Complex.le_def.mp (hq b)).1
    · simpa only [Complex.zero_im] using (Complex.le_def.mp (hq b)).2.symm
  exact (hX.dotProduct_mulVec_zero_iff _).mp hqz

#print axioms matched_reference_product_mulVec
#print axioms matched_reference_kernel_slice
end
end LeanSuite.PPTSlot
