import Suite.PrattResumeLabelDepthRightCalculus
namespace Pratt
open MeasureTheory Filter Set
open scoped Interval BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem pratt_label_depth_mean_interval_integrable_unrestricted (F : ℕ→ℂ)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    IntervalIntegrable (prattLabelDepthMean F) volume a b := by
  let P := prattLabelExpPrimeCut (max a b)
  let B := ∑ q∈P,‖F q‖
  apply IntegrableOn.intervalIntegrable
  have hInt : IntegrableOn (fun _ : ℝ=>B) (uIcc a b) volume :=
    integrableOn_const.mpr (Or.inr (isCompact_uIcc (a:=a) (b:=b)).measure_lt_top)
  refine Integrable.mono' hInt (pratt_label_depth_mean_measurable F).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_uIcc]
  refine Eventually.of_forall (fun t ht=>?_ )
  have ht₀ : 0≤t := (le_min ha hb).trans ht.1
  have hSub : prattLabelExpPrimeCut t⊆P := by
    intro q hq
    obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
    obtain ⟨h1,hq⟩:= Finset.mem_Icc.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨h1,hq.trans (Nat.floor_mono (Real.exp_le_exp.mpr ht.2))⟩,hp⟩
  have hh : 0≤B := Finset.sum_nonneg (fun q hq=>norm_nonneg _)
  have hSum : ‖∑ q∈prattLabelExpPrimeCut t,F q‖≤B :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q hq hs=>norm_nonneg _))
  unfold prattLabelDepthMean
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hSum (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left hh (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀)))

theorem pratt_label_depth_primitive_exact_unrestricted (F : ℕ→ℂ)
    (u : ℝ) (hu : 0≤u) :
    prattLabelDepthPrimitive F u=∫ t in (0:ℝ)..u,prattLabelDepthMean F t := by
  have hInt := pratt_label_depth_mean_interval_integrable_unrestricted F 0 u le_rfl hu
  apply Complex.ext
  · change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).re) t)=
      Complex.reCLM (∫ t in (0:ℝ)..u,prattLabelDepthMean F t)
    rw [←Complex.reCLM.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (pratt_label_depth_mean_coordinates F t).1.symm
  · change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).im) t)=
      Complex.imCLM (∫ t in (0:ℝ)..u,prattLabelDepthMean F t)
    rw [←Complex.imCLM.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (pratt_label_depth_mean_coordinates F t).2.symm

theorem pratt_label_depth_primitive_right_derivative_unrestricted (F : ℕ→ℂ)
    (u : ℝ) (hu : 0≤u) :
    HasDerivWithinAt (prattLabelDepthPrimitive F) (prattLabelDepthMean F u) (Ioi u) u := by
  have hInt := pratt_label_depth_mean_interval_integrable_unrestricted F 0 u le_rfl hu
  have hc : ContinuousWithinAt (prattLabelDepthMean F) (Ioi u) u :=
    (pratt_label_depth_mean_right_continuity F u).mono Ioi_subset_Ici_self
  have hm : StronglyMeasurableAtFilter (prattLabelDepthMean F) (𝓝[Ioi u] u) volume :=
    (pratt_label_depth_mean_measurable F).stronglyMeasurable.stronglyMeasurableAtFilter
  have H := (intervalIntegral.integral_hasDerivWithinAt_right (s:=Ici u) hInt hm hc).mono Ioi_subset_Ici_self
  exact H.congr (fun t ht=>(pratt_label_depth_primitive_exact_unrestricted F t (hu.trans (le_of_lt ht)))) 
    (pratt_label_depth_primitive_exact_unrestricted F u hu)


#print axioms pratt_label_depth_mean_interval_integrable_unrestricted
#print axioms pratt_label_depth_primitive_exact_unrestricted
#print axioms pratt_label_depth_primitive_right_derivative_unrestricted
end
end Pratt
