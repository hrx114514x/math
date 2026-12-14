import Suite.PPTV24QuantLocalSwitchGram
import Suite.PPTV24FlagBathCP
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {E : Type} [Fintype E]
local notation "X" => Matrix E E ℂ

theorem quantCompletion_from_AB (L U B : X) (hl : L.IsHermitian)
    (hu : U.PosSemidef) (hb : B.PosSemidef) (C c t : ℝ)
    (c0 : 0≤c) (t0 : 0<t) (hc : C^2≤4*c)
    (bound : ∀ z : E→ℂ, -(C*(Real.sqrt (form U z z).re)*(Real.sqrt (form B z z).re))≤
      (form L z z).re) :
    (L+(t:ℂ)•U+((c/t:ℝ):ℂ)•B).PosSemidef := by
  have hU := LeanSuite.GlueV10.real_smul_psd t t0.le hu
  have hB := LeanSuite.GlueV10.real_smul_psd (c/t) (div_nonneg c0 t0.le) hb
  have hp : (L+(t:ℂ)•U+((c/t:ℝ):ℂ)•B).IsHermitian := (hl.add hU.1).add hB.1
  refine ⟨hp,fun z=>?_⟩
  let u := (form U z z).re
  let b := (form B z z).re
  have u0 : 0≤u := (Complex.nonneg_iff.mp (hu.2 z)).1
  have b0 : 0≤b := (Complex.nonneg_iff.mp (hb.2 z)).1
  have p : 0≤t*u+(c/t)*b-C*(Real.sqrt u)*(Real.sqrt b) := by
    let x := t*(Real.sqrt u)
    let y := (C/2)*Real.sqrt b
    have ee : (x-y)^2=t^2*u+(C^2/4)*b-t*C*(Real.sqrt u)*(Real.sqrt b) := by
      dsimp only [x,y]
      rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt u0,Real.sq_sqrt b0]
      ring
    have lc : C^2/4≤c := by linarith only [hc]
    have g : t*(c/t)=c := by field_simp
    have g' : t*(t*u+(c/t)*b-C*(Real.sqrt u)*(Real.sqrt b))=
        t^2*u+c*b-t*C*(Real.sqrt u)*(Real.sqrt b) := by
      calc
        _ = t^2*u+(t*(c/t))*b-t*C*(Real.sqrt u)*(Real.sqrt b) := by ring
        _ = _ := by rw [g]
    apply nonneg_of_mul_nonneg_right _ t0
    rw [g']
    linarith only [sq_nonneg (x-y),ee,mul_le_mul_of_nonneg_right lc b0]
  change 0≤form (L+(t:ℂ)•U+((c/t:ℝ):ℂ)•B) z z
  have re : (form (L+(t:ℂ)•U+((c/t:ℝ):ℂ)•B) z z).re=
      (form L z z).re+t*u+(c/t)*b := by
    simp only [slotForm_add,LeanSuite.GlueV10.form_smulM,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,u,b]
  apply Complex.nonneg_iff.mpr
  constructor
  · rw [re]
    exact (by linarith only [p,bound z])
  · exact (Complex.conj_eq_iff_im.mp (LeanSuite.GlueV10.form_conj hp z z)).symm

#print axioms quantCompletion_from_AB
end
end LeanSuite.PPTSlot
