import Suite.PrattResumeSmoothTestNorm

namespace Pratt
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

private def rootStep (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.pi/2 - Real.arctan (((n:ℝ)+1)^2*(x-a)-((n:ℝ)+1))

private theorem rootStep_bounds (a : ℝ) (n : ℕ) (x : ℝ) :
    0≤rootStep a n x ∧ rootStep a n x≤Real.pi := by
  unfold rootStep
  constructor
  · linarith [Real.arctan_lt_pi_div_two (((n:ℝ)+1)^2*(x-a)-((n:ℝ)+1))]
  · linarith [Real.neg_pi_div_two_lt_arctan (((n:ℝ)+1)^2*(x-a)-((n:ℝ)+1))]

private theorem rootStep_limit (a x : ℝ) :
    Tendsto (fun n=>rootStep a n x) atTop
      (𝓝 ((Iic a).indicator (fun _ : ℝ=>Real.pi) x)) := by
  let u (n : ℕ) := (n:ℝ)+1
  let v (n : ℕ) := u n^2*(x-a)-u n
  have Tu : Tendsto u atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  by_cases H : x ≤ a
  · have T : Tendsto v atTop atBot := by
      apply tendsto_atBot.2
      intro z
      filter_upwards [(tendsto_atTop.1 Tu) (-z)] with n hn
      change u n^2*(x-a)-u n≤z
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u n)) (sub_nonpos.mpr H)]
    have S : Tendsto Real.arctan atBot (𝓝 (-(Real.pi/2))) :=
      Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    have P := (tendsto_const_nhds (x:=Real.pi/2)).sub (S.comp T)
    have K : Real.pi/2 - (-(Real.pi/2))=Real.pi := by ring
    have Hmem : x∈Iic a := H
    rw [indicator_of_mem Hmem]
    simpa only [rootStep,u,v,K,Function.comp_apply] using P
  · have C : 0<x-a := sub_pos.mpr (lt_of_not_ge H)
    have T : Tendsto v atTop atTop := by
      apply tendsto_atTop.2
      intro z
      filter_upwards [(tendsto_atTop.1 Tu) (max z (2/(x-a)))] with n hn
      have Z := (le_max_left _ _).trans hn
      have W := (le_max_right _ _).trans hn
      have W' : 2≤u n*(x-a) := (div_le_iff₀ C).1 W
      have U : 0≤u n := by dsimp [u]; positivity
      have K := mul_nonneg U (sub_nonneg.mpr W')
      change z≤u n^2*(x-a)-u n
      nlinarith only [K,Z]
    have S : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have P := (tendsto_const_nhds (x:=Real.pi/2)).sub (S.comp T)
    have Hmem : x∉Iic a := H
    rw [indicator_of_not_mem Hmem]
    simpa only [rootStep,u,v,sub_self,Function.comp_apply] using P

private theorem rootStep_integral_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    Tendsto (fun n=>∫ x,rootStep a n x ∂μ) atTop
      (𝓝 (μ.real (Iic a)*Real.pi)) := by
  have C (n : ℕ) : Continuous (rootStep a n) :=
    continuous_const.sub (Real.continuous_arctan.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))
  have R := tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ : ℝ=>Real.pi)
    (fun n=>(C n).aestronglyMeasurable) (integrable_const _)
    (fun n=>Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (rootStep_bounds a n x).1]
      exact (rootStep_bounds a n x).2)
    (Eventually.of_forall (rootStep_limit a))
  simpa only [integral_indicator_const Real.pi measurableSet_Iic,smul_eq_mul] using R

/-- Affine translates of arctan determine a real probability measure. -/
theorem pratt_arctan_affine_separates (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : ∀ b a : ℝ, 0<a →
      (∫ x,Real.arctan (b+a*x) ∂μ) = ∫ x,Real.arctan (b+a*x) ∂ν) :
    μ=ν := by
  apply Measure.ext_of_Iic
  intro a
  have eq (n : ℕ) : (∫ x,rootStep a n x ∂μ) = ∫ x,rootStep a n x ∂ν := by
    let u : ℝ := (n:ℝ)+1
    let b : ℝ := -(u^2*a)-u
    let c : ℝ := u^2
    have pos : 0<c := by dsimp [c,u]; positivity
    have h : rootStep a n = fun x=>Real.pi/2-Real.arctan (b+c*x) := by
      ext x
      change Real.pi/2-Real.arctan (u^2*(x-a)-u)=Real.pi/2-Real.arctan (b+c*x)
      congr 2
      dsimp [b,c]; ring
    have I (m : Measure ℝ) [IsProbabilityMeasure m] :
        Integrable (fun x=>Real.arctan (b+c*x)) m :=
      (integrable_const (μ:=m) (Real.pi/2)).mono'
        (Real.continuous_arctan.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun x=>by
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩)
    rw [h,integral_sub (integrable_const _) (I μ),integral_sub (integrable_const _) (I ν), E b c pos]
    simp
  have A := rootStep_integral_limit μ a
  have B := rootStep_integral_limit ν a
  have A' : Tendsto (fun n=>∫ x,rootStep a n x ∂ν) atTop
      (𝓝 (μ.real (Iic a)*Real.pi)) := A.congr' (Eventually.of_forall eq)
  have H := tendsto_nhds_unique A' B
  apply (ENNReal.toReal_eq_toReal (measure_ne_top μ _) (measure_ne_top ν _)).1
  change μ.real (Iic a)=ν.real (Iic a)
  exact mul_right_cancel₀ Real.pi_ne_zero H

theorem pratt_bounded_smooth_tests_separate (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : ∀ F : PrattBoundedSmoothTest, (∫ x,F.f x ∂μ) = ∫ x,F.f x ∂ν) :
    μ=ν := by
  apply pratt_arctan_affine_separates μ ν
  intro b a ha
  have H := E (prattArctanSmoothTest.affine b a ha)
  change (∫ x,Real.arctan (b+a*x)/(a*a) ∂μ) =
    ∫ x,Real.arctan (b+a*x)/(a*a) ∂ν at H
  rw [integral_div,integral_div] at H
  exact (div_left_inj' (mul_pos ha ha).ne').mp H

end
end Pratt

#print axioms Pratt.pratt_arctan_affine_separates
#print axioms Pratt.pratt_bounded_smooth_tests_separate
