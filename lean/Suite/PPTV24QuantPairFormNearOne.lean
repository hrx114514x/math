import Suite.PPTV24ProbeTraceDual
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "M" => Matrix D D ℂ
theorem quantitative_form_Cauchy (W : M) (p : W.PosSemidef) (u v : D→ℂ) :
    ‖form W u v‖≤Real.sqrt (form W u u).re*Real.sqrt (form W v v).re := by
  have q (x : D→ℂ) : (form W x x).re=quadSize (p.sqrt*ᵥx) := by
    rw [probe_form_sqrt W p]
    simpa [form] using congrArg Complex.re (form_one_real (p.sqrt*ᵥx))
  rw [q u,q v,probe_form_sqrt W p]
  exact probe_complex_cs _ _

theorem quantitative_pair_form_near_one (W : M) (p : W.PosSemidef) (a h k : D→ℂ)
    (an : form W a a=1) (e : ℝ) (e0 : 0≤e) (e1 : e≤1)
    (hn : (form W h h).re≤e^2) (kn : (form W k k).re≤e^2) :
    ‖form W (a-h) (a-k)-1‖≤3*e := by
  have u : Real.sqrt (form W h h).re≤e := by
    exact (Real.sqrt_le_iff.mpr ⟨e0,hn⟩)
  have v : Real.sqrt (form W k k).re≤e := by
    exact (Real.sqrt_le_iff.mpr ⟨e0,kn⟩)
  have x : ‖form W h a‖ ≤ e := (quantitative_form_Cauchy W p h a).trans (by
    rw [an, Complex.one_re, Real.sqrt_one, mul_one]
    exact u)
  have y : ‖form W a k‖ ≤ e := (quantitative_form_Cauchy W p a k).trans (by
    rw [an, Complex.one_re, Real.sqrt_one, one_mul]
    exact v)
  have z := (quantitative_form_Cauchy W p h k).trans
    (mul_le_mul u v (Real.sqrt_nonneg _) e0)
  have eq : form W (a-h) (a-k)-1=form W h k-(form W h a+form W a k) := by
    have H : form W (a-h) (a-k)=form W a a-form W h a-form W a k+form W h k := by
      simp only [form,Matrix.mulVec_sub,star_sub,dotProduct_sub,sub_dotProduct]
      ring
    rw [H,an]
    ring
  rw [eq]
  calc
    _ ≤ ‖form W h k‖+‖form W h a+form W a k‖ := norm_sub_le _ _
    _ ≤ ‖form W h k‖+(‖form W h a‖+‖form W a k‖) :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by nlinarith only [x,y,z,mul_le_mul_of_nonneg_left e1 e0]

#print axioms quantitative_pair_form_near_one
end
end LeanSuite.PPTSlot
