import Suite.PPTActivationForwardNormBridge
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
namespace PPTActivationHalf
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {D : Type} [Fintype D] [DecidableEq D]

def realTestUnit (i j : D) : Matrix D D ℂ :=
  Matrix.of fun a b=>if a=i ∧ b=j then 1 else 0

theorem real_matrix_functional_trace (f : Matrix D D ℂ→ₗ[ℝ]ℝ) :
    ∃ W : Matrix D D ℂ, W.IsHermitian ∧ ∀ Z : Matrix D D ℂ, Z.IsHermitian → f Z=(W*Z).trace.re := by
  classical
  let V : Matrix D D ℂ := Matrix.of fun i j =>
    (f (realTestUnit j i):ℂ)-Complex.I*(f (Complex.I•realTestUnit j i):ℂ)
  have coords (Z : Matrix D D ℂ) : (V*Z).trace.re=f Z := by
    have decomp : Z=∑ a,∑ b,((Z a b).re•realTestUnit a b+
        (Z a b).im•(Complex.I•realTestUnit a b)) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, realTestUnit,
        Matrix.of_apply]
      have eq (a b : D) : (↑(Z a b).re:ℂ)*(if i=a ∧ j=b then 1 else 0) +
          (↑(Z a b).im:ℂ)*(Complex.I*(if i=a ∧ j=b then 1 else 0)) =
          if i=a ∧ j=b then Z a b else 0 := by
        by_cases h : i=a ∧ j=b
        · simp only [if_pos h,mul_one]
          calc
            _ = ((Z a b).re:ℂ)+(Z a b).im*Complex.I := by ring
            _ = Z a b := Complex.re_add_im _
        · simp only [if_neg h,mul_zero,add_zero]
      calc
        Z i j = ∑ a,∑ b,if i=a ∧ j=b then Z a b else 0 := by
          symm
          simp [ite_and,Finset.sum_ite_eq']
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          simpa only [smul_eq_mul] using (eq a b).symm
    conv_rhs => rw [decomp]
    simp only [map_sum,map_add,map_smul,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [V,Matrix.of_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im]
    ring
  let W := (1/2:ℂ)•(V+Vᴴ)
  have hW : W.IsHermitian := by
    change Wᴴ=W
    simp [W,Matrix.conjTranspose_add,Matrix.conjTranspose_smul, add_comm]
  refine ⟨W,hW, fun Z hZ=>?_⟩
  have ct : (Vᴴ*Z).trace.re=(V*Z).trace.re := by
    have eq : (V*Z)ᴴ=Z*Vᴴ := by rw [Matrix.conjTranspose_mul,hZ.eq]
    rw [Matrix.trace_mul_comm,←eq,Matrix.trace_conjTranspose]
    rfl
  symm
  rw [show W*Z=(1/2:ℂ)•(V*Z+Vᴴ*Z) by simp [W,Matrix.smul_mul,add_mul],
    Matrix.trace_smul,Matrix.trace_add,smul_eq_mul,Complex.mul_re,Complex.add_re,ct,coords]
  norm_num [Complex.div_re,Complex.div_im]
  <;> ring

#print axioms real_matrix_functional_trace
end
end PPTActivationHalf
