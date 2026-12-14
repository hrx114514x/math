import Suite.PrattResumeLabelWassActualCompare

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2500000

/-- True limiting label weights have finite summed transport cost in the
positive s-coordinate of the manuscript's change of variables. -/
theorem pratt_labels_wass_actual_summable_s (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      (∑' q,∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassActualIntegrand c q s))<⊤ := by
  obtain ⟨c,hC,hP,hS,hTc,_,_⟩ := pratt_labels_sharp_tail_all_eps H
  obtain ⟨c',hTc',hRep,hShift⟩ := pratt_labels_wass_replacement_costs H
  have hId : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  refine ⟨c,hTc,?_⟩
  obtain ⟨hMI,hMS⟩ := pratt_labels_wass_model_integrated_all H
  let μ := volume.restrict (Ioi (0:ℝ))
  let A (q : ℕ) (s : ℝ) := ENNReal.ofReal (prattLabelWassModelIntegrand q s)
  let E (r : ℕ) := |c r-prattLabelRootModel r|
  let B (q : ℕ) (s : ℝ) := ∑' r,ENNReal.ofReal (prattLabelWassReplacementKernel E q r s)
  let C (q : ℕ) (s : ℝ) := ENNReal.ofReal (prattLabelWassShiftKernel c q s)
  have hAq (q : ℕ) : ∫⁻ s,A q s ∂μ=ENNReal.ofReal (∫ s in Ioi (0:ℝ),prattLabelWassModelIntegrand q s) := by
    unfold A
    rw [←ofReal_integral_eq_lintegral_ofReal (hMI q)]
    change ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),0≤prattLabelWassModelIntegrand q s
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun s hs=>by
      unfold prattLabelWassModelIntegrand
      split <;> first
      | exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (le_of_lt hs)) (abs_nonneg _)
      | exact le_rfl)
  have hA : (∑' q,∫⁻ s,A q s ∂μ)<⊤ := by
    simp_rw [hAq]
    rw [←ENNReal.ofReal_tsum_of_nonneg _ hMS]
    · exact ENNReal.ofReal_lt_top
    · intro q
      apply integral_nonneg_of_ae
      change ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),0≤prattLabelWassModelIntegrand q s
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun s hs=>by
        unfold prattLabelWassModelIntegrand
        split <;> first
        | exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (le_of_lt hs)) (abs_nonneg _)
        | exact le_rfl)
  have hB : (∑' q,∫⁻ s,B q s ∂μ)<⊤ := by
    apply lt_of_le_of_lt _ (pratt_label_wass_replacement_kernel_tonelli E (fun _=>abs_nonneg _) hRep)
    exact ENNReal.tsum_le_tsum (fun q=>lintegral_mono' Measure.restrict_le_self (le_refl _))
  have hCq (q : ℕ) : (∫⁻ s,C q s) =
      if q.Prime then ENNReal.ofReal (Real.log (q:ℝ)*|c q-prattLabelShiftedRootModel q|) else 0 := by
    unfold C
    rw [←ofReal_integral_eq_lintegral_ofReal (pratt_label_wass_shift_kernel_integrable c q)
      (Eventually.of_forall (pratt_label_wass_shift_kernel_nonneg c q)),pratt_label_wass_shift_kernel_exact]
    split <;> simp
  have hCC : (∑' q,∫⁻ s,C q s)<⊤ := by
    let f (q : ℕ) := Real.log (q:ℝ)*|c q-prattLabelShiftedRootModel q|
    have hF (q : ℕ) : 0≤f q := mul_nonneg (Real.log_natCast_nonneg _) (abs_nonneg _)
    have hLE (q : ℕ) : (∫⁻ s,C q s)≤ENNReal.ofReal (f q) := by rw [hCq]; split <;> simp [f]
    apply (ENNReal.tsum_le_tsum hLE).trans_lt
    rw [←ENNReal.ofReal_tsum_of_nonneg hF hShift]
    exact ENNReal.ofReal_lt_top
  have hC' : (∑' q,∫⁻ s,C q s ∂μ)<⊤ :=
    (ENNReal.tsum_le_tsum (fun q=>lintegral_mono' Measure.restrict_le_self (le_refl _))).trans_lt hCC
  have hQ (q : ℕ) :
      (∫⁻ s,ENNReal.ofReal (prattLabelWassActualIntegrand c q s) ∂μ)≤
        (∫⁻ s,A q s ∂μ)+(∫⁻ s,B q s ∂μ)+(∫⁻ s,C q s ∂μ) := by
    have hZ : ∀ᵐ s ∂μ,ENNReal.ofReal (prattLabelWassActualIntegrand c q s)≤
        A q s+B q s+C q s := by
      change ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun s hs=>pratt_label_wass_actual_integrand_compare c hC hP hS q s hs)
    have HA : AEMeasurable (A q) μ :=
      (pratt_label_wass_model_integrand_measurable q).aemeasurable.ennreal_ofReal
    have HC : AEMeasurable (C q) μ :=
      ((pratt_label_wass_shift_kernel_integrable c q).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).aemeasurable.ennreal_ofReal
    calc
      _ ≤ ∫⁻ s,A q s+B q s+C q s ∂μ := lintegral_mono_ae hZ
      _ = _ := by rw [lintegral_add_right' _ HC,lintegral_add_left' HA]
  apply (ENNReal.tsum_le_tsum hQ).trans_lt
  rw [ENNReal.tsum_add,ENNReal.tsum_add,ENNReal.add_lt_top]
  exact ⟨ENNReal.add_lt_top.mpr ⟨hA,hB⟩,hC'⟩

#print axioms pratt_labels_wass_actual_summable_s
end
end Pratt
