import Suite.PPTV24SpectralEntropyConcavity
import Mathlib.Analysis.Convex.Jensen
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
theorem spectral_entropy_finite_mixture (F : Finset I) (X : I→M) (w : I→ℝ)
    (hx : ∀ i,(X i).PosSemidef) (w0 : ∀ i∈F,0≤w i) (w1 : ∑ i∈F,w i=1)
    (Z : M) (eq : Z=∑ i∈F,(w i:ℂ)•X i) (hz : Z.PosSemidef) :
    ∑ i∈F,w i*vonNeumannSpectral (X i) (hx i).1≤vonNeumannSpectral Z hz.1 := by
  let V : M := hz.1.eigenvectorUnitary
  have vv : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hz.1.eigenvectorUnitary.property
  have v'v : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hz.1.eigenvectorUnitary.property
  let x (i : I) (a : A) := ((Vᴴ*X i*V) a a).re
  have x0 (i : I) (a : A) : 0≤x i a := spectralDiag_psd _ ((hx i).conjTranspose_mul_mul_same V) a
  have r (a : A) : hz.1.eigenvalues a=∑ i∈F,w i*x i a := by
    have H := spectral_own_diagonal Z hz.1
    change Vᴴ*Z*V=_ at H
    conv_lhs at H => rw [eq]
    have k := congrArg (fun W : M => (W a a).re) H
    simpa [x,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.re_sum,Complex.mul_re] using k.symm
  calc
    _ ≤ ∑ i∈F,w i*(∑ a,Real.negMulLog (x i a)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (spectral_entropy_le_diagonal _ (hx i) V vv v'v) (w0 i hi)
    _ = ∑ a,∑ i∈F,w i*Real.negMulLog (x i a) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      unfold vonNeumannSpectral
      apply Finset.sum_le_sum
      intro a _
      rw [r]
      exact Real.concaveOn_negMulLog.le_map_sum w0 w1 (fun i _=>x0 i a)

#print axioms spectral_entropy_finite_mixture
end
end LeanSuite.PPTSlot
