import Suite.PPTActivationHalfCoreVariance
namespace PPTActivationHalf
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

theorem trace_weighted_sum_psd_side {D : Type} [Fintype D]
    (W : Matrix D D ℂ) (T : I → Matrix D D ℂ) (p : I → ℝ) :
    (W*(∑ i,(p i:ℂ)•T i)).trace.re=∑ i,p i*(W*T i).trace.re := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

theorem weighted_one {D : Type} [Fintype D] [DecidableEq D] (p : I→ℝ) (ps : ∑ i,p i=1) :
    (∑ i,(p i:ℂ)•(1:Matrix D D ℂ))=1 := by
  rw [←Finset.sum_smul,←Complex.ofReal_sum,ps,Complex.ofReal_one,one_smul]

theorem half_trace_compression_obstruction
    (p : I→ℝ) (p0 : ∀ i,0≤p i) (ps : ∑ i,p i=1)
    (T : I→Matrix A A ℂ) (D : I→Matrix B B ℂ) (C : I→Matrix B A ℂ)
    (tH : ∀ i,(T i).IsHermitian) (dH : ∀ i,(D i).IsHermitian)
    (Dproj : ∀ i,C i*(C i)ᴴ=D i-D i*D i)
    (havg : ((∑ i,(p i:ℂ)•T i)-(1/2:ℂ)•(1:Matrix A A ℂ)).PosSemidef)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (xP : X.PosSemidef) (yP : Y.PosSemidef)
    (hc : ∀ i,((C i)ᴴ*Y*C i-T i*X*T i).PosSemidef) :
    X.trace.re≤Y.trace.re := by
  classical
  let M := ∑ i,(p i:ℂ)•T i
  have mH : M.IsHermitian := by
    change Mᴴ=M
    simp only [M,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      fun i=>(tH i).eq]
  have lower := (matrix_square_half_lower M mH havg).add
    (weighted_matrix_variance_psd T tH p p0 ps)
  have hL : (∑ i,(p i:ℂ)•(T i*T i)-(1/4:ℂ)•(1:Matrix A A ℂ)).PosSemidef := by
    convert lower using 1
    abel
  have hU0 := LeanSuite.PPTSlot.quant_source_psd_finite_sum Finset.univ _ (fun i _ =>
    PPTActivationEffects.nonneg_smul (matrix_quarter_cross_cap _ (dH i) _ (Dproj i)) (p0 i))
  have hU : ((1/4:ℂ)•(1:Matrix B B ℂ)-∑ i,(p i:ℂ)•(C i*(C i)ᴴ)).PosSemidef := by
    convert hU0 using 1
    simp only [smul_sub,Finset.sum_sub_distrib]
    conv_rhs => rw [←Finset.sum_smul,←Complex.ofReal_sum,ps,Complex.ofReal_one,one_smul]
  have l := trace_weighted_re_le_from_psd_diff _ _ X hL xP
  have u := trace_weighted_re_le_from_psd_diff _ _ Y hU yP
  rw [trace_weighted_sum_psd_side] at l u
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul] at l u
  have q (z : ℂ) : (((1/4:ℂ)*z).re) = (1/4:ℝ)*z.re := by
    norm_num [Complex.mul_re,Complex.div_re,Complex.div_im]
  rw [q] at l u
  have mid : (∑ i,p i*(X*(T i*T i)).trace.re) ≤
      ∑ i,p i*(Y*(C i*(C i)ᴴ)).trace.re := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (p0 i)
    have h := trace_re_le_from_psd_diff _ _ (hc i)
    rw [Matrix.trace_mul_cycle (T i) X (T i), Matrix.trace_mul_cycle ((C i)ᴴ) Y (C i)] at h
    rw [Matrix.trace_mul_cycle (T i) (T i) X, Matrix.trace_mul_cycle (C i) ((C i)ᴴ) Y] at h
    simpa only [Matrix.mul_assoc] using h
  linarith

#print axioms half_trace_compression_obstruction
end
end PPTActivationHalf
