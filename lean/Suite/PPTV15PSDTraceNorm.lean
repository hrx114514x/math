import Suite.PPTV15SupportedTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "M" => Matrix D D ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem matrix_matvec_quadSize (B : M) (v : D→ℂ) :
    quadSize (B*ᵥv) ≤ (∑ i, ∑ j, ‖B i j‖^2)*quadSize v := by
  unfold quadSize
  simp only [← Complex.sq_norm]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change ‖∑ j, B i j*v j‖^2 ≤ _
  have h := norm_sum_le (Finset.univ : Finset D) (fun j => B i j*v j)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖B i j‖) (fun j => ‖v j‖))

theorem trace_square_factor_norm (B : M) :
    (Bᴴ*B).trace.re = ∑ i, ∑ j, ‖B i j‖^2 := by
  have h (z : ℂ) : (star z*z).re=‖z‖^2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
    Matrix.conjTranspose_apply,h]
  rw [Finset.sum_comm]

/-- The source's old trace bound controls every fixed local vector
expectation, over the genuine positive matrix marginal. -/
theorem psd_quad_le_trace_mul_norm (A : M) (hA : A.PosSemidef) (v : D→ℂ) :
    (form A v v).re ≤ A.trace.re*quadSize v := by
  let B := hA.sqrt
  have e : Bᴴ*B=A := by
    rw [(show Bᴴ=B from hA.posSemidef_sqrt.isHermitian)]
    simpa [pow_two,B] using hA.sq_sqrt
  have eq : A=Bᴴ*1*B := by rw [Matrix.mul_one,e]
  nth_rw 1 [eq]
  rw [LeanSuite.GlueV10.pullback_form,form_one_real,Complex.ofReal_re,
    ← e,trace_square_factor_norm]
  exact matrix_matvec_quadSize B v

#print axioms psd_quad_le_trace_mul_norm
end
end LeanSuite.PPTSlot
