import Suite.PPTV15RealTraceProducts

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

theorem hermitian_trace_eigs (X : Matrix A A ℂ) (h : X.IsHermitian) :
    X.trace=∑ a, (h.eigenvalues a:ℂ) := by
  let U : Matrix A A ℂ := h.eigenvectorUnitary
  calc
    X.trace = (U * Matrix.diagonal (Complex.ofReal ∘ h.eigenvalues) * Uᴴ).trace := congrArg Matrix.trace h.spectral_theorem
    _ = (Matrix.diagonal (Complex.ofReal ∘ h.eigenvalues)).trace := by
      rw [Matrix.trace_mul_comm _ Uᴴ,← Matrix.mul_assoc]
      have e : Uᴴ*U=1 := by exact (Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property)
      rw [e,Matrix.one_mul]
    _ = _ := by simp [Matrix.trace]

theorem psd_trace_pos_of_nonzero (X : Matrix A A ℂ) (h : X.PosSemidef) (hx : X≠0) :
    0<X.trace.re := by
  rw [hermitian_trace_eigs X h.isHermitian,Complex.re_sum]
  simp only [Complex.ofReal_re]
  by_contra! hh
  have zeroes (a : A) : h.isHermitian.eigenvalues a=0 := by
    have q := Finset.single_le_sum (f := h.isHermitian.eigenvalues)
      (fun i _ => h.eigenvalues_nonneg i) (Finset.mem_univ a)
    linarith [h.eigenvalues_nonneg a]
  apply hx
  rw [h.isHermitian.spectral_theorem]
  simp [Function.comp_def,zeroes]

/-- A positive Hermitian matrix is bounded above by its trace times I. -/
theorem psd_trace_ceiling (X : Matrix A A ℂ) (h : X.PosSemidef) :
    (X.trace • (1:Matrix A A ℂ)-X).PosSemidef := by
  let U : Matrix A A ℂ := h.isHermitian.eigenvectorUnitary
  let q := h.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun a => X.trace-(q a:ℂ))
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro a
    rw [hermitian_trace_eigs X h.isHermitian]
    have z := Finset.single_le_sum (f := q) (fun i _ => h.eigenvalues_nonneg i) (Finset.mem_univ a)
    rw [← Complex.ofReal_sum,← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨by simpa using z,by simp⟩
  have e : U*Uᴴ=1 := by exact (Matrix.mem_unitaryGroup_iff.mp h.isHermitian.eigenvectorUnitary.property)
  have d : D = X.trace • (1:Matrix A A ℂ)-Matrix.diagonal (Complex.ofReal ∘ q) := by
    ext i j
    by_cases hij : i=j <;> simp [D,Matrix.one_apply,Matrix.diagonal_apply,hij]
  have t : U*D*Uᴴ=X.trace • (1:Matrix A A ℂ)-X := by
    rw [d,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,e]
    congr 1
    exact h.isHermitian.spectral_theorem.symm
  rw [← t]
  exact hD.mul_mul_conjTranspose_same U

#print axioms psd_trace_ceiling
#print axioms psd_trace_pos_of_nonzero
end
end LeanSuite.PPTSlot
