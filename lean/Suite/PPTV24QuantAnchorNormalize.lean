import Suite.PPTV24FastResetProperties
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form form_smulM)
noncomputable section
variable {E T : Type} [Fintype E]
local notation "M" => Matrix E E ℂ

theorem quantForm_sub_both (W : M) (a b : E→ℂ) :
    form W (a-b) (a-b)=form W a a+form W b b-form W a b-form W b a := by
  simp only [form,Matrix.mulVec_sub,star_sub,dotProduct_sub,sub_dotProduct]
  ring

theorem quant_normalize_near_unit_pairs (W : M) (p : W.PosSemidef) (c : T→E→ℂ)
    (ε : ℝ) (ep : 0≤ε) (eh : ε≤1/2)
    (h : ∀ x y, |(form W (c x) (c y)).re-1|≤ε) (x0 : T) :
    ∃ scale : ℝ, 0<scale ∧ scale≤2 ∧
      (((scale:ℂ)•W):M).PosSemidef ∧
      (form ((scale:ℂ)•W) (c x0) (c x0)).re=1 ∧
      (∀ x, (form ((scale:ℂ)•W) (c x0-c x) (c x0-c x)).re≤8*ε) ∧
      (((scale:ℂ)•W):M).trace.re≤2*W.trace.re := by
  classical
  let a := (form W (c x0) (c x0)).re
  have lo : 1/2≤a := by
    have h0 := (abs_le.mp (h x0 x0)).1
    dsimp only [a]
    linarith
  have ap : 0<a := by linarith
  let b := a⁻¹
  have bp : 0<b := inv_pos.mpr ap
  have bu : b≤2 := by
    rw [show b=1/a from (one_div a).symm,div_le_iff₀ ap]
    linarith
  refine ⟨b,bp,bu,LeanSuite.GlueV10.real_smul_psd b bp.le p,?_,?_,?_⟩
  · rw [form_smulM]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change a⁻¹*a=1
    exact inv_mul_cancel₀ ap.ne'
  · intro x
    have q1 := (abs_le.mp (h x0 x0)).2
    have q2 := (abs_le.mp (h x x)).2
    have q3 := (abs_le.mp (h x0 x)).1
    have q4 := (abs_le.mp (h x x0)).1
    have g : (form W (c x0-c x) (c x0-c x)).re≤4*ε := by
      rw [quantForm_sub_both]
      simp only [Complex.add_re,Complex.sub_re]
      linarith
    rw [form_smulM]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left g bp.le).trans
      (by have ee := mul_le_mul_of_nonneg_right bu (show 0≤4*ε by positivity); linarith)
  · rw [Matrix.trace_smul]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_right bu (Complex.nonneg_iff.mp (trace_psd_complex_nonneg W p)).1

#print axioms quant_normalize_near_unit_pairs
end
end LeanSuite.PPTSlot
