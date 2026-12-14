import Suite.PrattResumeLabelDepthPhaseMeanModel
import Suite.PrattResumeLabelDepthHeightMomentEnvelope
import Suite.PrattResumeLabelDepthLinearRootTransfer
import Suite.PrattResumeLabelDepthEmpiricalCovAlgebra
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1250000

def prattLabelDepthLinearRootMean (u : ℝ) : ℂ :=
  prattLabelPrimeEmpiricalMean (fun p=>(prattLabelDepthLinearRoot (Real.log u) p:ℂ)) u

def prattLabelDepthMeanDifferenceQuotient (u h : ℝ) : ℂ :=
  (prattLabelDepthPhaseMean u h-prattLabelDepthPhaseMean u 0)/((h:ℂ)*Complex.I)

theorem pratt_label_depth_empirical_mean_norm_le_mean_norm (F : ℕ→ℂ) (u : ℝ) :
    ‖prattLabelPrimeEmpiricalMean F u‖≤
      (∑ p∈prattLabelExpPrimeCut u,‖F p‖)/((prattLabelExpPrimeCut u).card:ℝ) := by
  unfold prattLabelPrimeEmpiricalMean
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem pratt_label_depth_mean_quotient_identity (u h : ℝ) :
    prattLabelPrimeEmpiricalMean (prattLabelDepthCenteredPhaseQuotient (Real.log u) h) u=
     prattLabelDepthMeanDifferenceQuotient u h := by
  unfold prattLabelDepthMeanDifferenceQuotient
  rw [funext (pratt_label_depth_phase_quotient_identity (Real.log u) h)]
  unfold prattLabelDepthPhaseMean prattLabelDepthAngle prattLabelDepthDephase
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul]
  simp_rw [div_eq_mul_inv,show ∀ z : ℂ,z*((h:ℂ)*Complex.I)⁻¹=
    ((h:ℂ)*Complex.I)⁻¹*z by intro z; ring]
  rw [pratt_label_empirical_mean_mul,pratt_label_empirical_mean_sub,pratt_label_empirical_mean_mul]

theorem pratt_labels_depth_linear_mean_approx (H : PrattLabelsExternalH) :
    ∃ L : ℝ,0<L ∧ ∀ᶠ u : ℝ in atTop,∀ h : ℝ,h≠0 →
      ‖prattLabelDepthMeanDifferenceQuotient u h-prattLabelDepthLinearRootMean u‖≤
        L*|h| *u^(1/20:ℝ) := by
  obtain ⟨K,hK,HK⟩ := pratt_labels_depth_shifted_height_second H
  let B := 6/Real.log 2
  have hB : 0<B := by unfold B; positivity
  refine ⟨B*K,by positivity,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℝ)] with u HKu hu
  intro h hh
  let P := prattLabelExpPrimeCut u
  let T := Real.log u
  let Q := prattLabelDepthCenteredPhaseQuotient T h
  have hT : 0≤T := Real.log_nonneg hu
  have hP (p : ℕ) (hp : p∈P) :
      ‖Q p-(prattLabelDepthLinearRoot T p:ℂ)‖≤(B*|h|)*((height p:ℝ)+T)^2 := by
    have H := pratt_label_depth_phase_quotient_error T h hT hh p (Finset.mem_filter.mp hp).2
    simpa only [Q,B,prattLabelDepthLinearRoot,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast] using H
  rw [←pratt_label_depth_mean_quotient_identity,prattLabelDepthLinearRootMean,←pratt_label_empirical_mean_sub]
  refine (pratt_label_depth_empirical_mean_norm_le_mean_norm _ u).trans ?_
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hP) (by positivity)).trans ?_
  rw [←Finset.mul_sum,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left HKu (by positivity)).trans_eq (by ring)

#print axioms pratt_labels_depth_linear_mean_approx
end
end Pratt
