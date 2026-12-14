import Suite.PPTV24ChoiGeneratorDerivative

namespace LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "D" => (depolarizeMap : E)
local notation "J" => PPTChoi.choi

theorem realClockWeight_deriv_complex (γ : ℝ) :
    HasDerivAt (fun t : ℝ=>((Real.exp (-(γ*t)):ℝ):ℂ)) ((-γ:ℝ):ℂ) 0 := by
  have d : HasDerivAt (fun t : ℝ=> -γ*t) (-γ) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul (-γ)
  have e := (Real.hasDerivAt_exp _).comp 0 d
  have e' : HasDerivAt (fun t : ℝ=>Real.exp (-(γ*t))) (-γ) 0 := by
    simpa only [Function.comp_apply,neg_mul,mul_zero,Real.exp_zero,one_mul] using e
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 e'

/-- Literal derivative of the defined reset curve, not just a formal
candidate sharing its stationary state. -/
theorem reset_has_choiGenerator (V : ℝ→E) (G : E) (γ : ℝ)
    (V0 : V 0=LinearMap.id) (VG : HasChoiGenerator V G) :
    HasChoiGenerator (semigroupReset V γ)
      (G+((-γ:ℝ):ℂ)•(LinearMap.id:E)+((γ:ℝ):ℂ)•D) := by
  let w (t : ℝ) := ((Real.exp (-(γ*t)):ℝ):ℂ)
  have wD : HasDerivAt w ((-γ:ℝ):ℂ) 0 := realClockWeight_deriv_complex γ
  have zD : HasDerivAt (fun t => 1-w t) (0-((-γ:ℝ):ℂ)) 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℂ)).sub wD
  have vJ := wD.smul VG
  have dJ := zD.smul (hasDerivAt_const (0:ℝ) (J D))
  have r := vJ.add dJ
  unfold HasChoiGenerator
  simp only [semigroupReset,mixDepolarize,choi_add_linear,choi_smul_linear,Complex.ofReal_sub,Complex.ofReal_one]
  have w0 : w 0=1 := by simp [w]
  simpa only [w,w0,V0,one_smul,smul_zero,Complex.ofReal_neg,sub_neg_eq_add,zero_add,
    mul_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,sub_self,add_zero] using r

theorem choiGenerator_rescale (V : ℝ→E) (G : E) (τ : ℝ)
    (VG : HasChoiGenerator V G) :
    HasChoiGenerator (fun t=>V (τ*t)) (((τ:ℝ):ℂ)•G) := by
  have d : HasDerivAt (fun t : ℝ=>τ*t) τ 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul τ
  have h := VG.scomp_of_eq 0 d (by simp)
  simpa only [HasChoiGenerator,choi_smul_linear,Function.comp_apply,Complex.real_smul] using h

#print axioms reset_has_choiGenerator
#print axioms choiGenerator_rescale
end
end LeanSuite.PPTSlot
