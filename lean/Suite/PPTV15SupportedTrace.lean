import Suite.PPTV15CompressionTrace
import Suite.PPTV15ContractionTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "M" => Matrix D D ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem psd_trace_re_nonneg (A : M) (hA : A.PosSemidef) : 0≤A.trace.re := by
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.diag_apply,← diagonal_form_single A i]
  exact (Complex.nonneg_iff.mp (hA.2 _)).1

theorem psd_product_trace_re_nonneg (A B : M) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0≤(A*B).trace.re := by
  let S := hB.sqrt
  have hs : Sᴴ=S := hB.posSemidef_sqrt.isHermitian
  have hb : S*S=B := by simpa [S,pow_two] using hB.sq_sqrt
  have Hp := hA.mul_mul_conjTranspose_same S
  rw [hs] at Hp
  have e : (S*A*S).trace=(A*B).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm S,Matrix.mul_assoc,hb]
  rw [← e]
  exact psd_trace_re_nonneg _ Hp

theorem real_smul_proj_dominates (P A : M) (hP : P.IsHermitian) (hPP : P*P=P)
    (hA : A.IsHermitian) (hSupport : P*A*P=A) (K : ℝ) (hK : entryMass A≤K) :
    (((K:ℂ)•P)-A).PosSemidef := by
  have hK0 := (entryMass_nonneg A).trans hK
  have h0 : P.PosSemidef := by
    have he : Pᴴ*P=P := by rw [(show Pᴴ=P from hP),hPP]
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hh := (LeanSuite.GlueV10.real_smul_psd K hK0 h0).isHermitian.sub hA
  refine ⟨hh,fun v => ?_⟩
  change 0 ≤ form (((K:ℂ)•P)-A) v v
  have sa : (form A v v).re ≤ K*quadSize (P*ᵥv) := by
    have z := form_norm_bound A (P*ᵥv) (P*ᵥv)
    rw [← pow_two,quadRoot_sq] at z
    have p := (Complex.abs_re_le_norm (form A (P*ᵥv) (P*ᵥv))).trans z
    have q := (abs_le.mp (p.trans (mul_le_mul_of_nonneg_right hK (quadSize_nonneg _)))).2
    rw [← LeanSuite.GlueV10.pullback_form,(show Pᴴ=P from hP),hSupport] at q
    exact q
  have ep : form P v v=(quadSize (P*ᵥv):ℂ) := by
    have e := LeanSuite.GlueV10.pullback_form (1:M) P v
    rw [(show Pᴴ=P from hP),Matrix.mul_one,hPP,form_one_real] at e
    exact e
  have es : form (((K:ℂ)•P)-A) v v = (K:ℂ)*form P v v-form A v v := by
    simp only [LeanSuite.GlueV10.form,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec_assoc,
      dotProduct_smul,smul_eq_mul]
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,?_⟩
  · rw [es,ep,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
    linarith
  · exact ((Complex.conj_eq_iff_im.mp (LeanSuite.GlueV10.form_conj hh v v))).symm

/-- Supported diagonal blocks cost at most their matrix norm times
the fixed projection marginal trace. This is the core O(t⁻³)×O(t⁻²)
trace estimate, with no spectrally normalized test basis assumption. -/
theorem trace_le_supported_entryMass (P A B : M) (hP : P.IsHermitian) (hPP : P*P=P)
    (hA : A.IsHermitian) (hSupport : P*A*P=A) (hB : B.PosSemidef) (K : ℝ) (hK : entryMass A≤K) :
    (A*B).trace.re ≤ K*(P*B).trace.re := by
  have ep := psd_product_trace_re_nonneg _ _ (real_smul_proj_dominates P A hP hPP hA hSupport K hK) hB
  rw [Matrix.sub_mul,smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ep
  linarith

#print axioms trace_le_supported_entryMass
end
end LeanSuite.PPTSlot
