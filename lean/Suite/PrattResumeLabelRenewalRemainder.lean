import Suite.PrattResumeLabelRenewalBounds

namespace Pratt
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 1900000

/-- The untruncated renewal equation with its actual running mean,
uniformly over all normalized signed label test functions. -/
theorem pratt_labels_renewal_standard_remainder (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      |prattLabelRenewalProfile (labelCost g) u-prattLabelRenewalMean (labelCost g) u|
        ≤K*u^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_label_actual_renewal_first H a ha ha'
  let C := prattLabelRenewalCorrectionConstant
  have hC : 0≤C := by
    unfold C prattLabelRenewalCorrectionConstant
    exact mul_nonneg (by positivity : 0≤8/Real.log 2)
      (tsum_nonneg (fun (_:ℕ)=>by positivity))
  refine ⟨K+18+C,by linarith,?_⟩
  intro u hu g hg
  have hU : 0<u := by linarith
  have hUp : 1≤u := by linarith
  let f := labelCost g
  let R := prattLabelRenewalProfile f u
  let J := prattLabelRenewalMean f u
  let R₀ := prattLabelRenewalProfile g u
  let B := prattLabelPrimeChildModel ⌊Real.exp u⌋₊ f
  let D := prattLabelRenewalCorrection f u
  have HB : B/u=J+(R+D)/u := by
    unfold B J prattLabelRenewalMean R D
    rw [pratt_label_renewal_partial_source f u hU.le]
    ring
  have H := HK u hu g hg
  change |R-R₀-B/u|≤K*u^(-a) at H
  have HR := pratt_label_renewal_profile_bound g hg u hU.le
  have HR₀ := pratt_label_renewal_root_bound g hg u hU
  have HD := pratt_label_renewal_correction_std g hg u
  have Hsum : |R+D|≤8+C := (abs_add_le _ _).trans (add_le_add HR HD)
  have HQ : |(R+D)/u|≤(8+C)/u := by
    rw [abs_div,abs_of_pos hU]
    exact div_le_div_of_nonneg_right Hsum hU.le
  change |R-J|≤(K+18+C)*u^(-a)
  rw [show R-J=(R-R₀-B/u)+(R₀+(R+D)/u) by linarith only [HB] ]
  refine (abs_add_le _ _).trans ((add_le_add H ((abs_add_le _ _).trans (add_le_add HR₀ HQ))).trans ?_)
  have hPow : 1/u≤u^(-a) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hUp (by linarith)
  calc
    _ = K*u^(-a)+(18+C)*(1/u) := by ring
    _ ≤ K*u^(-a)+(18+C)*u^(-a) := add_le_add_left (mul_le_mul_of_nonneg_left hPow (by linarith)) _
    _ = _ := by ring

#print axioms pratt_labels_renewal_standard_remainder
end
end Pratt
