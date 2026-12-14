import Suite.PrattResumeLabelDepthFiniteDifference
import Suite.PrattResumeLabelDepthHeightMomentEnvelope
import Suite.PrattResumeLabelDepthLinearRootTransfer
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def prattLabelPrimeMeanSqNorm (F : ℕ→ℂ) (u : ℝ) : ℝ :=
  prattLabelDepthMeanSquare (fun p=>‖F p‖) u

theorem pratt_label_depth_phase_linear_error_l2 (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>prattLabelPrimeMeanSqNorm (fun p=>
      prattLabelDepthCenteredPhaseQuotient (Real.log u) (u^(-(1/10:ℝ))) p-
        (prattLabelDepthLinearRoot (Real.log u) p:ℂ)) u) atTop (𝓝 0) := by
  obtain ⟨K,hK,HK⟩ := pratt_label_depth_shifted_height_fourth H
  let B := 6/Real.log 2
  have hB : 0<B := by unfold B; positivity
  have hD : Tendsto (fun u : ℝ=>B^2*K*u^(-(1/10:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0<(1/10:ℝ))).const_mul (B^2*K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall (fun u=>by unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare; positivity)) ?_
  filter_upwards [HK,eventually_ge_atTop (1:ℝ)] with u hu hU
  let P := prattLabelExpPrimeCut u
  let T := Real.log u
  let h := u^(-(1/10:ℝ))
  have hT : 0≤T := Real.log_nonneg hU
  have hu₀ : 0<u := by linarith
  have hh : 0<h := by unfold h; positivity
  have hP (p : ℕ) (hp : p∈P) :
      ‖prattLabelDepthCenteredPhaseQuotient T h p-(prattLabelDepthLinearRoot T p:ℂ)‖^2≤
        (B^2*h^2)*((height p:ℝ)+T)^4 := by
    have H := pratt_label_depth_phase_quotient_error T h hT hh.ne' p (Finset.mem_filter.mp hp).2
    have H' := (pow_le_pow_left₀ (norm_nonneg _) H 2)
    rw [abs_of_pos hh] at H'
    simpa only [prattLabelDepthLinearRoot,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast] using H'.trans_eq (by unfold B; ring)
  unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hP) (by positivity)).trans ?_
  rw [←Finset.mul_sum,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0≤B^2*h^2)).trans_eq ?_
  have he : h^2*u^(1/10:ℝ)=u^(-(1/10:ℝ)) := by
    change (u^(-(1/10:ℝ)))^2*u^(1/10:ℝ)=_
    rw [←Real.rpow_natCast (u^(-(1/10:ℝ))) 2,←Real.rpow_mul hu₀.le,←Real.rpow_add hu₀]
    congr 1
    norm_num
  rw [show B^2*h^2*(K*u^(1/10:ℝ))=B^2*K*(h^2*u^(1/10:ℝ)) by ring,he]

#print axioms pratt_label_depth_phase_linear_error_l2
end
end Pratt
