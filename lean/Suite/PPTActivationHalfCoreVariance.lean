import Suite.PPTV15RealTraceProducts
import Suite.PPTV24QuantSourceArrays
import Suite.PPTActivationEffects
namespace PPTActivationHalf
open LeanSuite.PPTSlot (trace_psd_complex_nonneg psd_product_trace_re_nonneg)
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

theorem matrix_hermitian_sq_psd {D : Type} [Fintype D] [DecidableEq D]
    (M : Matrix D D ℂ) (h : M.IsHermitian) : (M*M).PosSemidef := by
  simpa only [h.eq] using Matrix.posSemidef_conjTranspose_mul_self M

theorem trace_re_le_from_psd_diff {D : Type} [Fintype D] [DecidableEq D]
    (U V : Matrix D D ℂ) (h : (V-U).PosSemidef) : U.trace.re≤V.trace.re := by
  have p := (Complex.nonneg_iff.mp (trace_psd_complex_nonneg _ h)).1
  simp only [Matrix.trace_sub,Complex.sub_re] at p
  exact sub_nonneg.mp p

theorem trace_weighted_re_le_from_psd_diff {D : Type} [Fintype D] [DecidableEq D]
    (U V W : Matrix D D ℂ) (h : (V-U).PosSemidef) (hw : W.PosSemidef) :
    (W*U).trace.re≤(W*V).trace.re := by
  have j := psd_product_trace_re_nonneg _ _ hw h
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at j
  exact sub_nonneg.mp j

theorem weighted_matrix_variance_psd (T : I→Matrix A A ℂ) (herm : ∀ i,(T i).IsHermitian)
    (p : I→ℝ) (p0 : ∀ i,0≤p i) (ps : ∑ i,p i=1) :
    let M := ∑ i,(p i:ℂ)•T i
    ( (∑ i,(p i:ℂ)•(T i*T i))-M*M).PosSemidef := by
  classical
  dsimp only
  let M := ∑ i,(p i:ℂ)•T i
  have mH : M.IsHermitian := by
    change Mᴴ=M
    simp only [M,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      fun i=>(herm i).eq]
  have P : (∑ i,(p i:ℂ)•((T i-M)*(T i-M))).PosSemidef :=
    LeanSuite.PPTSlot.quant_source_psd_finite_sum _ _
       (fun i _=>PPTActivationEffects.nonneg_smul (matrix_hermitian_sq_psd _ ((herm i).sub mH)) (p0 i))
  have E : (∑ i,(p i:ℂ)•((T i-M)*(T i-M))) =
      (∑ i,(p i:ℂ)•(T i*T i))-M*M := by
    simp only [sub_mul,Matrix.mul_sub,smul_sub,Finset.sum_sub_distrib]
    have a : (∑ i,(p i:ℂ)•(T i*M))=M*M := by
      calc
        _ = (∑ i, (p i:ℂ) • T i) * M := by simp only [Matrix.sum_mul,Matrix.smul_mul]
        _ = M*M := rfl
    have b : (∑ i,(p i:ℂ)•(M*T i))=M*M := by
      calc
        _ = M * (∑ i, (p i:ℂ) • T i) := by simp only [Matrix.mul_sum,Matrix.mul_smul]
        _ = M*M := rfl
    have d : (∑ i,(p i:ℂ)•(M*M))=M*M := by
      rw [←Finset.sum_smul,←Complex.ofReal_sum,ps,Complex.ofReal_one,one_smul]
    rw [a,b,d,sub_self,sub_zero]
  rwa [E] at P

theorem matrix_square_half_lower (M : Matrix A A ℂ) (hM : M.IsHermitian)
    (h : (M-(1/2:ℂ)•(1:Matrix A A ℂ)).PosSemidef) :
    (M*M-(1/4:ℂ)•(1:Matrix A A ℂ)).PosSemidef := by
  let K := M-(1/2:ℂ)•(1:Matrix A A ℂ)
  have v : (K*K+K).PosSemidef := (matrix_hermitian_sq_psd K h.1).add h
  have E : K*K+K=M*M-(1/4:ℂ)•(1:Matrix A A ℂ) := by
    simp only [K,sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rwa [E] at v

theorem matrix_quarter_cross_cap (D : Matrix B B ℂ) (hD : D.IsHermitian)
    (C : Matrix B A ℂ) (rel : C*Cᴴ=D-D*D) :
    ((1/4:ℂ)•(1:Matrix B B ℂ)-C*Cᴴ).PosSemidef := by
  let K := D-(1/2:ℂ)•(1:Matrix B B ℂ)
  have Kherm : K.IsHermitian := by
    change Kᴴ=K
    simp only [K,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      hD.eq,show star (1/2:ℂ)=(1/2:ℂ) by simp]
  have p := matrix_hermitian_sq_psd K Kherm
  have E : K*K=(1/4:ℂ)•(1:Matrix B B ℂ)-C*Cᴴ := by
    rw [rel]
    simp only [K,sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rwa [E] at p

#print axioms weighted_matrix_variance_psd
#print axioms matrix_square_half_lower
#print axioms matrix_quarter_cross_cap
end
end PPTActivationHalf
