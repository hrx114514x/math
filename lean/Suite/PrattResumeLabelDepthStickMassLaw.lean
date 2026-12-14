import Suite.PrattResumeLabelDepthStickMoments
import Suite.PrattResumeLabelAbsoluteErrorConvergence
namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1450000

theorem pratt_label_stick_residual_bounds (n : ℕ) :
    ∀ᵐ U ∂prattWalkUniformProduct, 0≤prattLabelStickResidual U n ∧ prattLabelStickResidual U n≤1 := by
  filter_upwards [pratt_walk_uniform_ae] with U hU
  exact ⟨(pratt_label_stick_finite_mass U hU n).1.le,
    Finset.prod_le_one (fun j _=>(sub_pos.mpr (hU j).2).le)
      (fun j _=>sub_le_self _ (hU j).1.le)⟩

theorem pratt_label_stick_weight_bounds (n : ℕ) :
    ∀ᵐ U ∂prattWalkUniformProduct, 0≤prattLabelStickWeight U n ∧ prattLabelStickWeight U n≤1 := by
  filter_upwards [pratt_walk_uniform_ae] with U hU
  have h := (pratt_label_stick_finite_mass U hU n).2.1
  exact ⟨h.1.le,h.2.le⟩

theorem pratt_label_stick_residual_integrable (n : ℕ) :
    Integrable (fun U=>prattLabelStickResidual U n) prattWalkUniformProduct := by
  refine (integrable_const (1:ℝ)).mono' (pratt_label_stick_residual_measurable n).aestronglyMeasurable ?_
  filter_upwards [pratt_label_stick_residual_bounds n] with U hU
  rw [Real.norm_of_nonneg hU.1]
  exact hU.2

theorem pratt_label_stick_weight_power_integrable (n k : ℕ) :
    Integrable (fun U=>prattLabelStickWeight U n^k) prattWalkUniformProduct := by
  refine (integrable_const (1:ℝ)).mono' ((pratt_label_stick_weight_measurable n).pow_const k).aestronglyMeasurable ?_
  filter_upwards [pratt_label_stick_weight_bounds n] with U hU
  rw [Real.norm_of_nonneg (pow_nonneg hU.1 _)]
  exact pow_le_one₀ hU.1 hU.2

theorem pratt_label_stick_mass_sums_one :
    ∀ᵐ U ∂prattWalkUniformProduct, HasSum (prattLabelStickWeight U) 1 := by
  have hE (n : ℕ) : ∫ U,‖prattLabelStickResidual U n‖ ∂prattWalkUniformProduct=(1/2:ℝ)^n := by
    have H := (pratt_label_stick_moments n 1).1
    norm_num at H
    refine (integral_congr_ae ?_).trans H
    filter_upwards [pratt_label_stick_residual_bounds n] with U hU
    exact Real.norm_of_nonneg hU.1
  have hS : Summable (fun n=>∫ U,‖prattLabelStickResidual U n‖ ∂prattWalkUniformProduct) := by
    simp only [hE]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have H := (pratt_label_absolute_error_converges prattWalkUniformProduct
    (fun n U=>prattLabelStickResidual U n) pratt_label_stick_residual_integrable hS).1
  filter_upwards [H,pratt_walk_uniform_ae] with U hU hU'
  have hR : Tendsto (prattLabelStickResidual U) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hU.1.tendsto_atTop_zero
  have hp (n : ℕ) : 0≤prattLabelStickWeight U n := (pratt_label_stick_finite_mass U hU' n).2.1.1.le
  have hs : Summable (prattLabelStickWeight U) :=
    summable_of_sum_range_le hp (fun n=>(pratt_label_stick_finite_mass U hU' n).2.2.le)
  rw [Summable.hasSum_iff_tendsto_nat hs]
  have he (n : ℕ) : (∑ j∈Finset.range n,prattLabelStickWeight U j)=1-prattLabelStickResidual U n := by
    linarith [pratt_label_stick_telescopes U n]
  simpa only [he,sub_zero] using tendsto_const_nhds.sub hR

theorem pratt_label_stick_squared_mass_expectation :
    (∫ U, (∑' n,prattLabelStickWeight U n^2) ∂prattWalkUniformProduct)=1/2 := by
  have h (n : ℕ) : (∫ U,prattLabelStickWeight U n^2 ∂prattWalkUniformProduct)=(1/3:ℝ)^(n+1) := by
    have H := (pratt_label_stick_moments n 2).2
    norm_num at H ⊢
    exact H
  have h' (n : ℕ) : (∫ U,‖prattLabelStickWeight U n^2‖ ∂prattWalkUniformProduct)=(1/3:ℝ)^(n+1) := by
    simp only [Real.norm_of_nonneg (sq_nonneg _),h]
  have hS : HasSum (fun n : ℕ=>(1/3:ℝ)^(n+1)) (1/2) := by
    have H := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/3:ℝ)) (by norm_num : (1/3:ℝ)<1)).mul_right (1/3:ℝ)
    simpa only [←pow_succ,show (1-(1/3:ℝ))⁻¹*(1/3)=1/2 by norm_num] using H
  have hs : Summable (fun n=> ∫ U,‖prattLabelStickWeight U n^2‖ ∂prattWalkUniformProduct) := by
    simpa only [h'] using hS.summable
  have H := hasSum_integral_of_summable_integral_norm (fun n=>pratt_label_stick_weight_power_integrable n 2) hs
  rw [show (fun n=>∫ U,prattLabelStickWeight U n^2 ∂prattWalkUniformProduct)=
      (fun n=> (1/3:ℝ)^(n+1)) from funext h] at H
  exact H.unique hS

#print axioms pratt_label_stick_mass_sums_one
#print axioms pratt_label_stick_squared_mass_expectation
end
end Pratt
