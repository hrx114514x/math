import Suite.PPTV24GrowingSeedActualFold
namespace LeanSuite.PPTSlot
noncomputable section

theorem seed_real_axis_has_derivative (F : ℂ→ℂ) (v : ℝ)
    (FA : AnalyticAt ℂ F (v:ℂ)) :
    HasDerivAt (fun x : ℝ => (F (x:ℂ)).re) (deriv F (v:ℂ)).re v := by
  have c : HasDerivAt F (deriv F (v:ℂ)) (v:ℂ) := FA.differentiableAt.hasDerivAt
  have rc := c.hasFDerivAt.restrictScalars ℝ
  have f : HasDerivAt (F ∘ Complex.ofRealCLM) (deriv F (v:ℂ)) v := by
    have c' := rc.comp_hasDerivAt v Complex.ofRealCLM.hasDerivAt
    have e : ((ContinuousLinearMap.smulRight (1:ℂ→L[ℂ]ℂ) (deriv F (v:ℂ))).restrictScalars ℝ) (1:ℂ)=
        deriv F (v:ℂ) := by
      change (1:ℂ) * deriv F (v:ℂ)=_
      exact one_mul _
    have of1 : Complex.ofRealCLM (1:ℝ)=(1:ℂ) := Complex.ofReal_one
    rwa [of1,e] at c'
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v f

theorem seed_real_axis_derivative_is_re (F : ℂ→ℂ) (v : ℝ) (FA : AnalyticAt ℂ F (v:ℂ)) :
    deriv (fun x : ℝ => (F (x:ℂ)).re) v=(deriv F (v:ℂ)).re :=
  (seed_real_axis_has_derivative F v FA).deriv
#print axioms seed_real_axis_derivative_is_re
end
end LeanSuite.PPTSlot
