import Suite.PrattResumeLabelDepthMarkedSubsequences
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_marked_normalized_cdf (B : ℕ→ℝ) (u t : ℝ) (hu : 0<u)
    (hM : 0<∑ q∈prattLabelExpPrimeCut u,prattLabelMarkedLawWeight q) :
    ((prattLabelNormalizedMarkedLaw B u : Measure (Icc (0:ℝ) 1×ℝ))
      {z | (z.1:ℝ)≤t}).toReal=
      prattLabelMarkedMassBelow u t/prattLabelMarkedMassBelow u 1 := by
  let Q := prattLabelExpPrimeCut u
  have he (s : ℝ) :
      Q.filter (fun q=>(prattLabelMarkedLawPosition u q:ℝ)≤s)=
        Q.filter (fun q=>prattLabelChildMass u q≤s) := by
    ext q
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hq=>by rw [pratt_label_marked_law_position_exact u hu hq])
  have hfull : Q.filter (fun q=>prattLabelChildMass u q≤1)=Q := by
    rw [←he]
    exact Finset.filter_eq_self.mpr (fun q _=>(prattLabelMarkedLawPosition u q).property.2)
  rw [prattLabelNormalizedMarkedLaw,dif_pos hM,pratt_label_finite_atomic_probability_apply]
  change (ENNReal.ofReal ((∑ q∈Q.filter (fun q=>(prattLabelMarkedLawPosition u q:ℝ)≤t),
    prattLabelMarkedLawWeight q)/(∑ q∈Q,prattLabelMarkedLawWeight q))).toReal=_
  rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg (fun q hq=>
    pratt_label_marked_law_weight_nonneg u q (Finset.mem_filter.mp hq).1)) hM.le),he]
  unfold prattLabelMarkedMassBelow
  change (∑ q∈Q.filter (fun q=>prattLabelChildMass u q≤t),prattLabelMarkedLawWeight q)/
      (∑ q∈Q,prattLabelMarkedLawWeight q)=
        ((∑ q∈Q.filter (fun q=>prattLabelChildMass u q≤t),prattLabelMarkedLawWeight q)/u)/
        ((∑ q∈Q.filter (fun q=>prattLabelChildMass u q≤1),prattLabelMarkedLawWeight q)/u)
  rw [hfull]
  field_simp [hu.ne',hM.ne']

theorem pratt_label_marked_normalized_cdf_tendsto (B : ℕ→ℝ) (t : ℝ)
    (ht : 0≤t) (ht' : t≤1) :
    Tendsto (fun u=>((prattLabelNormalizedMarkedLaw B u : Measure (Icc (0:ℝ) 1×ℝ))
      {z | (z.1:ℝ)≤t}).toReal) atTop (𝓝 t) := by
  have hf := pratt_labels_depth_marked_mass_first_margin 1 (by norm_num) (by norm_num)
  have htL := pratt_labels_depth_marked_mass_first_margin t ht ht'
  have hD := htL.div hf (by norm_num)
  rw [div_one] at hD
  refine hD.congr' ?_
  filter_upwards [hf.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop (1:ℝ)] with u hM hu
  have hU : 0<u := by linarith
  have hW : 0<∑ q∈prattLabelExpPrimeCut u,prattLabelMarkedLawWeight q := by
    have hf : (prattLabelExpPrimeCut u).filter (fun q : ℕ=>Real.log (q:ℝ)/u≤1)=prattLabelExpPrimeCut u := by
      apply Finset.filter_eq_self.mpr
      intro q hq
      change prattLabelChildMass u q≤1
      rw [←pratt_label_marked_law_position_exact u hU hq]
      exact (prattLabelMarkedLawPosition u q).property.2
    change 0<prattLabelMarkedMassBelow u 1 at hM
    unfold prattLabelMarkedMassBelow at hM
    rw [hf] at hM
    exact (div_pos_iff.mp hM).resolve_right (fun h=>not_lt_of_ge hU.le h.2)|>.1
  exact (pratt_label_marked_normalized_cdf B u t hU hW).symm

#print axioms pratt_label_marked_normalized_cdf_tendsto
end
end Pratt
