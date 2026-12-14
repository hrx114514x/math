import Suite.PPTV15NearEstimates
import Suite.PPTV15ChoiPT
import Suite.PPTV15SupportedTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
local notation "M" => Matrix (D×B) (D×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

def anchorMarginalValue (X : M) (a : D→ℂ) : ℝ := (form (bobMarginal X) a a).re

def normalizeAtAnchor (X : M) (a : D→ℂ) : M :=
  (((anchorMarginalValue X a)⁻¹:ℝ):ℂ) • X

theorem bobMarginal_smul (X : M) (c : ℂ) : bobMarginal (c•X)=c•bobMarginal X := by
  ext i j
  simp only [bobMarginal,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- Exact positive trace rescaling in the source. An O(t) perturbation
of the normalized anchor permits restoring value one with bounded
multipliers and preserving all PSD/PPT symmetries. -/
theorem normalizeAtAnchor_checked (X : M) (a : D→ℂ) (hX : X.PosSemidef)
    (hXr : ptWord X=X) (hXl : ptLabel X=X)
    (h : 1/2≤anchorMarginalValue X a) :
    (normalizeAtAnchor X a).PosSemidef ∧
      ptWord (normalizeAtAnchor X a)=normalizeAtAnchor X a ∧
      ptLabel (normalizeAtAnchor X a)=normalizeAtAnchor X a ∧
      form (bobMarginal (normalizeAtAnchor X a)) a a=1 ∧
      (normalizeAtAnchor X a).trace.re≤2*X.trace.re := by
  let k := anchorMarginalValue X a
  have hk : 0<k := by dsimp [k]; linarith
  have hkm : k⁻¹≤2 := (inv_le_iff_one_le_mul₀ hk).mpr (by change 1≤2 * anchorMarginalValue X a; linarith)
  have hr : 0≤form (bobMarginal X) a a := by
    rw [bobMarginal_eq_marginalL]
    exact (LeanSuite.GlueV10.marginalL_psd hX).2 _
  have er : form (bobMarginal X) a a=(k:ℂ) := by
    apply Complex.ext <;> simp [k,anchorMarginalValue,(Complex.nonneg_iff.mp hr).2]
  refine ⟨LeanSuite.GlueV10.real_smul_psd _ (inv_nonneg.mpr hk.le) hX,?_,?_,?_,?_⟩
  · simp only [normalizeAtAnchor,ptWord_smul,hXr]
  · exact congrArg (fun C => ((k⁻¹:ℝ):ℂ)•C) hXl
  · change form (bobMarginal (((k⁻¹:ℝ):ℂ)•X)) a a=1
    rw [bobMarginal_smul,LeanSuite.GlueV10.form_smulM,er,← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hk),Complex.ofReal_one]
  · change ((((k⁻¹:ℝ):ℂ)•X).trace).re≤_
    rw [Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_right hkm (psd_trace_re_nonneg X hX)

#print axioms normalizeAtAnchor_checked
end
end LeanSuite.PPTSlot
