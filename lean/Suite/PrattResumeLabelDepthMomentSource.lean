import Suite.PrattResumeLabelDepthMomentKernel
import Suite.PrattResumeLabelDepthNearAll
import Suite.PrattResumeLabelDepthActualNormalizedMoments
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelDepthRootPhase (z : ℂ) (g : ℕ→ℝ) (p : ℕ) : ℂ :=
  prattLabelDepthGenerating z g p/(Real.log (p:ℝ):ℂ)

/-- The two uniform prime-root phase estimates (zmean) and (zmixed), with the
literal Gamma kernel and actual finite prime expectation. -/
theorem pratt_labels_depth_prime_phase_moments (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop, ∀ z w : ℂ, ‖z‖≤1→‖w‖≤1→7/8≤z.re→7/8≤w.re →
      ∀ g h : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      ‖prattLabelPrimeEmpiricalMean (prattLabelDepthRootPhase z g) u-
        prattLabelDepthAmplitude z g*(u:ℂ)^(z-1)‖≤K*u^(-(2/5:ℝ)) ∧
      ‖prattLabelPrimeEmpiricalMean
          (fun p=>prattLabelDepthRootPhase z g p*star (prattLabelDepthRootPhase w h p)) u-
        prattLabelDepthAmplitude z g*prattLabelDepthAmplitude (star w) h*
          prattLabelDepthMixedKernel z (star w)*(u:ℂ)^(z+star w-2)‖≤K*u^(-(2/5:ℝ)) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_label_depth_actual_normalized_moments H B hB
  obtain ⟨J,hJ,HJ⟩:=pratt_labels_depth_generating_mean_near_arc H (2/5) (by norm_num) (by norm_num)
  obtain ⟨L,hL,HL⟩:=pratt_labels_depth_near_second_moment H
  refine ⟨K+J+L,by positivity,?_⟩
  filter_upwards [HK,HL,eventually_ge_atTop (4:ℝ)] with u HKu HLu hu
  intro z w hz hw hZ hW g h hg hh
  let F := prattLabelDepthGenerating z g
  let G := prattLabelDepthGenerating w h
  have hu₀ : 0<u := by linarith
  have huC : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu₀.ne'
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
  obtain ⟨HF,HG⟩:=HKu F G hF hG
  have HM := (HJ u hu z hz hZ g hg).2
  rw [pratt_label_depth_factor_eq_cpow _ hu₀] at HM
  have HS := HLu z w hz hw hZ hW g h hg hh
  rw [pratt_label_depth_mixed_kernel_coeff z w hz hw hZ hW g h] at HS
  have hPow : (u:ℂ)^(z+star w-1)/(u:ℂ)=(u:ℂ)^(z+star w-2) := by
    rw [show z+star w-1=(z+star w-2)+1 by ring,Complex.cpow_add _ _ huC,Complex.cpow_one,
      mul_div_cancel_right₀ _ huC]
  have HD : ‖(prattLabelDepthMean (fun p=>F p*star (G p)) u)/(u:ℂ)-
        prattLabelDepthAmplitude z g*prattLabelDepthAmplitude (star w) h*
          prattLabelDepthMixedKernel z (star w)*(u:ℂ)^(z+star w-2)‖≤L*u^(-(2/5:ℝ)) := by
    rw [←hPow,←mul_div_assoc,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu₀]
    exact (div_le_div_of_nonneg_right HS hu₀.le).trans_eq (by
      have he := Real.rpow_sub hu₀ (3/5) 1
      rw [Real.rpow_one] at he
      rw [mul_div_assoc,←he]
      congr 1
      norm_num)
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add HF HM).trans (by
      rw [←add_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) (by positivity)))
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add HG HD).trans (by
      rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

#print axioms pratt_labels_depth_prime_phase_moments
end
end Pratt
