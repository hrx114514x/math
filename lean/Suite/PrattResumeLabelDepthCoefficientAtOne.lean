import Suite.PrattResumeLabelDepthCoefficientContinuous
import Suite.PrattResumeLabelRenewalMeasureSource
namespace Pratt
open Filter MeasureTheory
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2100000

theorem pratt_label_depth_generating_one (g : ℕ→ℝ) (p : ℕ) :
    prattLabelDepthGenerating 1 g p=(labelCost g p:ℂ) := by
  unfold prattLabelDepthGenerating
  simp only [one_pow,one_mul]
  rw [←Complex.ofReal_sum,pratt_down_words_label_sum]

theorem pratt_labels_depth_leading_coefficient_at_one (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    prattLabelDepthLeadingCoefficient 1 (prattLabelDepthGenerating 1 g)=Complex.ofReal (∑' q : ℕ,(g q*c q:ℝ)) := by
  obtain ⟨A,hA,c',hC',hP',hCs',hML',hMdl⟩:=pratt_labels_renewal_measure_source H (1/4) (by norm_num) (by norm_num)
  have hTc' := pratt_label_mass_limit_from_l1 (1/4) A (by norm_num) c' hML'
  have hEq : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  let G := prattLabelDepthGenerating 1 g
  let C := prattLabelDepthLeadingCoefficient 1 G
  have hFun (u : ℝ) : prattLabelDepthMean G u=(prattLabelRenewalProfile (labelCost g) u:ℂ) := by
    unfold prattLabelDepthMean prattLabelRenewalProfile prattLabelExpPrimeSum
    simp only [G,prattLabelExpPrimeCut,pratt_label_depth_generating_one,Complex.ofReal_mul,Complex.ofReal_sum]
  have hTsub : Tendsto (fun u : ℝ=>prattLabelRenewalProfile (labelCost g) u) atTop (𝓝 (∑' q,g q*c q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have HE : Tendsto (fun u : ℝ=>A*u^(-(1/4:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul A
    have HB : ∀ᶠ u : ℝ in atTop, ‖prattLabelRenewalProfile (labelCost g) u-(∑' q,g q*c q)‖≤
        A*u^(-(1/4:ℝ)) := by
      filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
      simpa only [Real.norm_eq_abs] using (hMdl g hg).2 u hu
    exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) HB HE
  have hT : Tendsto (prattLabelDepthMean G) atTop (𝓝 (((∑' q,g q*c q):ℝ):ℂ)) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hTsub
    rw [show prattLabelDepthMean G=(fun u=>Complex.ofReal (prattLabelRenewalProfile (labelCost g) u)) from funext hFun]
    exact hh
  have hTc₁ : Tendsto (prattLabelDepthMean G) atTop (𝓝 C) := by
    obtain ⟨K,hK,HK⟩:=pratt_labels_depth_generating_mean_near_arc H (2/5) (by norm_num) (by norm_num)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have HE : Tendsto (fun u : ℝ=>K*u^(-(2/5:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).const_mul K
    have HB : ∀ᶠ u : ℝ in atTop, ‖prattLabelDepthMean G u-C‖≤K*u^(-(2/5:ℝ)) := by
      filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
      simpa only [G,C,prattLabelDepthFactor,sub_self,zero_mul,Complex.exp_zero,mul_one,one_mul]
        using (HK u hu 1 (by norm_num) (by norm_num) g hg).2
    exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) HB HE
  change C=Complex.ofReal (∑' q : ℕ,g q*c q)
  exact tendsto_nhds_unique hTc₁ hT

#print axioms pratt_labels_depth_leading_coefficient_at_one
end
end Pratt
