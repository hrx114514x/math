import Suite.PrattResumeLabelDepthGeneratingMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_depth_primitive_finite (F : ℕ→ℂ) (u : ℝ) (hu : 0≤u) :
    prattLabelDepthPrimitive F u=
      (∑ p∈prattLabelExpPrimeCut u,F p/(p:ℂ))-prattLabelDepthMean F u := by
  apply Complex.ext
  · rw [Complex.sub_re,Complex.re_sum,(pratt_label_depth_mean_coordinates F u).1]
    change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).re) t)=_
    rw [pratt_label_renewal_primitive _ u hu]
    unfold prattLabelExpPrimeCut
    simp only [←Complex.ofReal_natCast,Complex.div_ofReal_re]
  · rw [Complex.sub_im,Complex.im_sum,(pratt_label_depth_mean_coordinates F u).2]
    change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).im) t)=_
    rw [pratt_label_renewal_primitive _ u hu]
    unfold prattLabelExpPrimeCut
    simp only [←Complex.ofReal_natCast,Complex.div_ofReal_im]

theorem pratt_label_depth_poly_continuous (g : ℕ→ℝ) (p : ℕ) :
    Continuous (fun z=>prattLabelDepthGenerating z g p) := by
  unfold prattLabelDepthGenerating
  exact continuous_finset_sum _ (fun w hw=>(continuous_id.pow _).mul continuous_const)

theorem pratt_label_depth_mean_phase_continuous (g : ℕ→ℝ) (u : ℝ) :
    Continuous (fun z=>prattLabelDepthMean (prattLabelDepthGenerating z g) u) := by
  unfold prattLabelDepthMean
  exact continuous_const.mul (continuous_finset_sum _ (fun p hp=>pratt_label_depth_poly_continuous g p))

theorem pratt_label_depth_primitive_phase_continuous (g : ℕ→ℝ) (u : ℝ) (hu : 0≤u) :
    Continuous (fun z=>prattLabelDepthPrimitive (prattLabelDepthGenerating z g) u) := by
  have H (z : ℂ) := pratt_label_depth_primitive_finite (prattLabelDepthGenerating z g) u hu
  simp only [H]
  exact (continuous_finset_sum _ (fun p hp=>(pratt_label_depth_poly_continuous g p).div_const _)).sub
    (pratt_label_depth_mean_phase_continuous g u)

theorem pratt_labels_depth_leading_coefficient_continuous (H : PrattLabelsExternalH) (g : ℕ→ℝ)
    (hg : ∀ q,q.Prime→|g q|≤1) :
    ContinuousOn (fun z=>prattLabelDepthLeadingCoefficient z (prattLabelDepthGenerating z g))
      {z:ℂ | ‖z‖≤1 ∧ 7/8≤z.re} := by
  let S := {z:ℂ | ‖z‖≤1 ∧ 7/8≤z.re}
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  let a : ℝ := 2/5
  let r : ℝ := 7/8
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_mean_primitive_relation H a (by norm_num [a]) (by norm_num [a])
  let V (z : ℂ) (t : ℝ) :=
    prattLabelDepthFactor (-z) t*prattLabelDepthError z (prattLabelDepthGenerating z g) t
  have hp (z : ℂ) (hz : z∈S) (q : ℕ) (hq : q.Prime) : ‖prattLabelDepthGenerating z g q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz.1 g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hMean : ContinuousOn (fun z=>∫ t in Ioi (4:ℝ),V z t) S := by
    apply MeasureTheory.continuousOn_of_dominated (bound:=fun t : ℝ=>K*t^(-(a+r)))
    · intro z hz
      have hA := pratt_label_depth_primitive_continuous _ B hB (hp z hz)
      have hf : Measurable (prattLabelDepthFactor (-z)) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
      exact (hf.mul ((pratt_label_depth_mean_measurable _).sub
        ((measurable_const.mul hA.measurable).div Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    · intro z hz
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun t ht=>by
        have ht₀ : 0<t := by linarith [show 4<t from ht]
        have ht₁ : 1≤t := by linarith [show 4<t from ht]
        unfold V
        rw [norm_mul,pratt_label_depth_factor_norm _ _ ht₀,Complex.neg_re]
        have hPow : t^(-z.re)≤t^(-r) := Real.rpow_le_rpow_of_exponent_le ht₁ (by
          have h := hz.2
          unfold r
          linarith)
        refine (mul_le_mul hPow (HK t (le_of_lt ht) z hz.1 g hg) (norm_nonneg _) (by positivity)).trans_eq ?_
        calc
          _ = K*(t^(-r)*t^(-a)) := by ring
          _ = _ := by rw [←Real.rpow_add ht₀,show -r+-a= -(a+r) by ring])
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num [a,r] : -(a+r)< -1) (by norm_num : (0:ℝ)<4)).const_mul K
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun t ht=>by
        have hF : Continuous (fun z:ℂ=>prattLabelDepthFactor (-z) t) :=
          Complex.continuous_exp.comp (continuous_neg.mul continuous_const)
        have hM := pratt_label_depth_mean_phase_continuous g t
        have hA := pratt_label_depth_primitive_phase_continuous g t (by linarith [show 4<t from ht])
        exact (hF.mul (hM.sub ((continuous_id.mul hA).div_const _))).continuousOn)
  have hF4 : Continuous (fun z:ℂ=>prattLabelDepthFactor (-z) 4) :=
    Complex.continuous_exp.comp (continuous_neg.mul continuous_const)
  have hA4 := pratt_label_depth_primitive_phase_continuous g 4 (by norm_num)
  exact (hF4.mul hA4).continuousOn.add hMean

#print axioms pratt_labels_depth_leading_coefficient_continuous
end
end Pratt
