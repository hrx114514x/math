import Suite.PrattResumeLabelDepthPhaseMeanLinear
import Suite.PrattResumeLabelDepthDyadicCauchy
import Suite.PrattResumeLabelDepthVarianceCoefficientLimit
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_labels_depth_linear_root_mean_limit (H : PrattLabelsExternalH) :
    ∃ β : ℂ,Tendsto prattLabelDepthLinearRootMean atTop (𝓝 β) := by
  obtain ⟨K,hK,HK⟩ := pratt_labels_depth_phase_mean_model H
  obtain ⟨B,hB,HB⟩ := pratt_label_depth_phase_model_local_amplitude_bound H
  obtain ⟨L,hL,HL⟩ := pratt_labels_depth_linear_mean_approx H
  have hStep := pratt_label_depth_phase_step_punctured.mono_right nhdsWithin_le_nhds
  have hSmall := hStep.eventually (Metric.ball_mem_nhds (0:ℝ) (by norm_num : 0<(1/2:ℝ)))
  have hZ := hStep.eventually pratt_label_depth_phase_re_near_one
  have H₀ := HK.and (HL.and ((hStep.eventually HB).and (hZ.and (hSmall.and (eventually_ge_atTop (1:ℝ))))))
  obtain ⟨U,H⟩:=eventually_atTop.mp H₀
  have hU : 0<U := by linarith [(H U le_rfl).2.2.2.2.2]
  refine pratt_label_depth_dyadic_cauchy prattLabelDepthLinearRootMean U (4*K+6*B+3*L) (1/20)
    hU (by positivity) (by norm_num) ?_
  intro u v hu huv hvu
  obtain ⟨hKu,hLu,hBv,hZu,hSu,hUu⟩:=H u hu
  obtain ⟨hKv,hLv,_,_,_,_⟩:=H v (hu.trans huv)
  let h := prattLabelDepthPhaseStep u
  have hu₀ : 0<u := by linarith
  have hh : 0<h := by unfold h prattLabelDepthPhaseStep; positivity
  have hh' : |h|≤1/2 := by
    have H : |h|<1/2 := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hSu
    exact H.le
  let ε := K*u^(-(2/5:ℝ))
  have hE : K*v^(-(2/5:ℝ))≤ε :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu₀ huv (by norm_num)) hK.le
  let J := prattLabelDepthPhaseMean
  let M := prattLabelDepthPhaseMeanModel
  have hz₀ : 7/8≤(prattLabelDepthAngle 0).re := by norm_num [prattLabelDepthAngle]
  have hz : 7/8≤(prattLabelDepthAngle h).re := hZu
  have hJh : ‖J v h-J u h‖≤2*ε+6*B*h^2 := by
    rw [show J v h-J u h=(J v h-M v h)+(M v h-M u h)+(M u h-J u h) by ring]
    have h₁ := (hKv h hz).trans hE
    have h₂ := pratt_label_depth_phase_model_step u v h B hUu huv hvu hh' hBv
    have h₃ : ‖M u h-J u h‖≤ε := by rw [norm_sub_rev]; exact hKu h hz
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans_eq (by ring)
  have hJ₀ : ‖J v 0-J u 0‖≤2*ε := by
    have he : M v 0=M u 0 := by simp [M,prattLabelDepthPhaseMeanModel,prattLabelDepthAngle]
    rw [show J v 0-J u 0=(J v 0-M v 0)+(M u 0-J u 0) by rw [he]; ring]
    have h₁ := (hKv 0 hz₀).trans hE
    have h₂ : ‖M u 0-J u 0‖≤ε := by rw [norm_sub_rev]; exact hKu 0 hz₀
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  let Q := prattLabelDepthMeanDifferenceQuotient
  have hQ : ‖Q v h-Q u h‖≤(4*K+6*B)*u^(-(1/20:ℝ)) := by
    unfold Q prattLabelDepthMeanDifferenceQuotient
    rw [←sub_div,show (J v h-J v 0)-(J u h-J u 0)=(J v h-J u h)-(J v 0-J u 0) by ring,
      norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hJh hJ₀)) hh.le).trans ?_
    have hH : h^2/h=h := by rw [pow_two,mul_div_cancel_right₀ _ hh.ne']
    have hExp : ε/h=K*u^(-(3/10:ℝ)) := by
      unfold ε h prattLabelDepthPhaseStep
      rw [mul_div_assoc,←Real.rpow_sub hu₀]
      congr 1
      norm_num
    rw [show (2*ε+6*B*h^2+2*ε)/h=4*(ε/h)+6*B*(h^2/h) by ring,hH,hExp]
    have hP₁ : u^(-(3/10:ℝ))≤u^(-(1/20:ℝ)) := Real.rpow_le_rpow_of_exponent_le hUu (by norm_num)
    have hP₂ : h≤u^(-(1/20:ℝ)) := Real.rpow_le_rpow_of_exponent_le hUu (by norm_num)
    rw [show 4*(K*u^(-(3/10:ℝ)))=(4*K)*u^(-(3/10:ℝ)) by ring]
    exact ((add_le_add (mul_le_mul_of_nonneg_left hP₁ (by positivity : 0≤4*K))
      (mul_le_mul_of_nonneg_left hP₂ (by positivity : 0≤6*B))).trans_eq (by ring))
  let F := prattLabelDepthLinearRootMean
  have hp : h*u^(1/20:ℝ)=u^(-(1/20:ℝ)) := by
    unfold h prattLabelDepthPhaseStep
    rw [←Real.rpow_add hu₀]; congr 1; norm_num
  have hvp : v^(1/20:ℝ)≤2*u^(1/20:ℝ) := by
    refine (Real.rpow_le_rpow (by linarith) hvu (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hu₀.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) (show (1/20:ℝ)≤1 by norm_num)).trans_eq
        (Real.rpow_one 2)) (by positivity)
  have hF₁ : ‖Q u h-F u‖≤L*u^(-(1/20:ℝ)) := by
    exact (hLu h hh.ne').trans_eq (by rw [abs_of_pos hh,mul_assoc,hp])
  have hF₂ : ‖F v-Q v h‖≤2*L*u^(-(1/20:ℝ)) := by
    rw [norm_sub_rev]
    refine (hLv h hh.ne').trans ((mul_le_mul_of_nonneg_left hvp (by positivity)).trans_eq ?_)
    rw [abs_of_pos hh,show L*h*(2*u^(1/20:ℝ))=2*L*(h*u^(1/20:ℝ)) by ring,hp]
  rw [show F v-F u=(F v-Q v h)+(Q v h-Q u h)+(Q u h-F u) by ring]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hF₂ hQ)) hF₁)).trans_eq (by ring)

#print axioms pratt_labels_depth_linear_root_mean_limit
end
end Pratt
