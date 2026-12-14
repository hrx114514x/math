import Suite.PrattResumeLabelRenewalMeanCalculus

namespace Pratt
open MeasureTheory Set
open scoped Interval Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- The original quantitative ordinary renewal mean, for each normalized
signed weight g with one constant uniform in g. H is the sole number
theoretic premise. The stronger large-label tail is a separate claim. -/
theorem pratt_labels_renewal_mean_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      ∃ c : ℝ,∀ u : ℝ,4≤u →
        |prattLabelRenewalProfile (labelCost g) u-c|≤K*u^(-a) ∧
        |prattLabelPrimeChildModel ⌊Real.exp u⌋₊ (labelCost g)-u*c|≤K*u^(1-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_renewal_standard_remainder H a ha ha'
  let C := prattLabelRenewalCorrectionConstant
  have hC : 0≤C := mul_nonneg (by positivity : 0≤8/Real.log 2)
    (tsum_nonneg (fun (_:ℕ)=>by positivity))
  have hKa : 0≤K/a := div_nonneg hK.le ha.le
  refine ⟨K+K/a+8+C,by linarith,?_⟩
  intro g hg
  let f := labelCost g
  let R := prattLabelRenewalProfile f
  let J := prattLabelRenewalMean f
  let D (u : ℝ) := (R u-J u)/u
  have hJ : ContinuousOn J (Ici 4) := pratt_label_mean_continuousOn g hg
  have hDer : ∀ u∈Ioi (4:ℝ)\prattLabelLogJumps,HasDerivAt J (D u) u := by
    intro u hu
    exact pratt_label_mean_derivative g hg u (by have H : 4<u := hu.1; linarith) hu.2
  have hMeasJ : Measurable J := by
    unfold J prattLabelRenewalMean
    exact (intervalIntegral.continuous_primitive (pratt_label_profile_intervalIntegrable g hg) 0).measurable.div
      measurable_id
  have hDM : Measurable D := ((pratt_label_profile_measurable f).sub hMeasJ).div measurable_id
  have hDB : ∀ u∈Ioi (4:ℝ),|D u|≤K*u^(-a-1) := by
    intro u hu
    have hU : 0<u := by have H : 4<u := hu; linarith
    unfold D
    rw [abs_div,abs_of_pos hU]
    refine (div_le_div_of_nonneg_right (HK u (show 4<u from hu).le g hg) hU.le).trans_eq ?_
    rw [Real.rpow_sub hU,Real.rpow_one]
    ring
  obtain ⟨c,hc⟩:=pratt_label_renewal_primitive_limit J D 4 a K (by norm_num) ha hK.le hDM
    hJ prattLabelLogJumps pratt_label_log_jumps_countable hDer hDB
  refine ⟨c,?_⟩
  intro u hu
  have hU : 0<u := by linarith
  have hUp : 1≤u := by linarith
  constructor
  · change |R u-c|≤_
    rw [show R u-c=(R u-J u)+(J u-c) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (HK u hu g hg) (hc u hu)).trans ?_)
    exact (show K*u^(-a)+K/a*u^(-a)=(K+K/a)*u^(-a) by ring).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hU.le _))
  · let E := prattLabelRenewalCorrection f u
    have HA := pratt_label_renewal_partial_source f u hU.le
    have HJ : (∫ t in (0:ℝ)..u,prattLabelRenewalProfile f t)=u*J u := by
      unfold J prattLabelRenewalMean
      field_simp [hU.ne']
    rw [HA,HJ]
    change |R u+u*J u+E-u*c|≤_
    rw [show R u+u*J u+E-u*c=(R u+E)+u*(J u-c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hU]
    have H := (add_le_add ((abs_add_le _ _).trans
      (add_le_add (pratt_label_renewal_profile_bound g hg u hU.le)
        (pratt_label_renewal_correction_std g hg u))) (mul_le_mul_of_nonneg_left (hc u hu) hU.le))
    refine H.trans ?_
    have Hpow : 1≤u^(1-a) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hUp (by linarith : 0≤1-a)
    rw [show u*(K/a*u^(-a))=(K/a)*u^(1-a) by
      rw [show u*(K/a*u^(-a))=(K/a)*(u*u^(-a)) by ring]
      have HH : u*u^(-a)=u^(1-a) := by
        rw [show u*u^(-a)=u^(1:ℝ)*u^(-a) by rw [Real.rpow_one],←Real.rpow_add hU,sub_eq_add_neg]
      rw [HH] ]
    refine (add_le_add_right (le_mul_of_one_le_right (show 0≤8+C by linarith) Hpow) _).trans ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hU.le _)

#print axioms pratt_labels_renewal_mean_source
end
end Pratt
