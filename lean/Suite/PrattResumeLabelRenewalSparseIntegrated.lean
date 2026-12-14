import Suite.PrattResumeLabelRenewalSparseWindow
import Suite.PrattResumeLabelRenewalMeasureSource
import Suite.PrattResumeLabelRenewalMassLimit
import Suite.PrattResumeLabelRenewalMeanCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace Pratt
open MeasureTheory Set Real Filter
open scoped BigOperators Classical Interval Topology
noncomputable section
set_option maxHeartbeats 3800000

theorem pratt_label_integral_tail_power (a u v : ℝ) (ha : 0<a)
    (hu : 0<u) (huv : u≤v) :
    (∫ t in u..v,t^(-a-1))=(u^(-a)-v^(-a))/a := by
  have H (t : ℝ) (ht : t∈uIcc u v) :
      HasDerivAt (fun t : ℝ=>t^(-a)/(-a)) (t^(-a-1)) t := by
    have h₀ : 0<t := hu.trans_le ((uIcc_of_le huv ▸ ht).1)
    convert (hasDerivAt_rpow_const (p:=-a) (Or.inl h₀.ne')).div_const (-a) using 1
    field_simp [ha.ne']
  have HC : ContinuousOn (fun t : ℝ=>t^(-a-1)) (uIcc u v) :=
    continuousOn_id.rpow_const (fun t ht=>Or.inl (hu.trans_le ((uIcc_of_le huv ▸ ht).1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H HC.intervalIntegrable]
  ring

theorem pratt_label_integral_log_tail (u v : ℝ) (hu : 0<u) (huv : u≤v) :
    (∫ t in u..v,1/t)=Real.log v-Real.log u := by
  have H (t : ℝ) (ht : t∈uIcc u v) :
      HasDerivAt Real.log (1/t) t := by
    have h₀ : 0<t := hu.trans_le ((uIcc_of_le huv ▸ ht).1)
    simpa only [one_div] using Real.hasDerivAt_log h₀.ne'
  have HC : ContinuousOn (fun t : ℝ=>1/t) (uIcc u v) :=
    continuousOn_const.div continuousOn_id (fun t ht=> (hu.trans_le ((uIcc_of_le huv ▸ ht).1)).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt H HC.intervalIntegrable

theorem pratt_label_sparse_profile_zero (g : ℕ→ℝ) (Z t : ℝ) (ht : t≤Z)
    (hg : ∀ q : ℕ,(q:ℝ)≤Real.exp Z → g q=0) :
    prattLabelRenewalProfile (labelCost g) t=0 := by
  unfold prattLabelRenewalProfile prattLabelExpPrimeSum
  rw [Finset.sum_eq_zero,mul_zero]
  intro p hp
  have hpE : (p:ℝ)≤Real.exp t := (Nat.le_floor_iff (Real.exp_pos _).le).mp
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  exact prattLabelCost_zero_below g (p+1) p (by omega) (fun q hq=>
    hg q ((by exact_mod_cast (show q≤p by omega) : (q:ℝ)≤p).trans
      (hpE.trans (Real.exp_le_exp.mpr ht))))

/-- Fully actual, signed finite-window integration of the large-label
renewal equation. The two remaining replacements for the tail are the
root-integral approximation and its cutoff extension. -/
theorem pratt_labels_renewal_sparse_integrated (H : PrattLabelsExternalH)
    (a B : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 1<B) :
    ∃ K Z₀ : ℝ,0<K ∧ 4≤Z₀ ∧ ∃ c : ℕ→ℝ,
      (∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) Filter.atTop (𝓝 (c q))) ∧
      ∀ Z : ℝ,Z₀≤Z→∀ g : ℕ→ℝ,
      (∀ q : ℕ,(q:ℝ)≤Real.exp Z→g q=0) → (∀ q,q.Prime→|g q|≤1) →
      |(∑' q,g q*c q)-
        (∫ t in Z..(Z^B),prattLabelRenewalProfile g t/t)|≤
        K*((Real.log Z/Z)*Z^(-a)+(Real.log Z)/Z^5+(Z^B)^(-a)) := by
  obtain ⟨K,Z₀,hK,hZ₀,HK⟩:=pratt_labels_renewal_sparse_window_source H a B ha ha' hB
  obtain ⟨A,hA,HA⟩:=pratt_labels_renewal_standard_remainder H a ha ha'
  obtain ⟨L,hL,c,hC,hP,hSum,hL1,hRep⟩:=pratt_labels_renewal_measure_source H a ha ha'
  let C₁ := K/a
  let C₂ := K*(B-1)
  let C₃ := A+L
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hC₂ : 0≤C₂ := by unfold C₂; exact mul_nonneg hK.le (sub_nonneg.mpr hB.le)
  have hC₃ : 0<C₃ := by unfold C₃; positivity
  refine ⟨C₁+C₂+C₃,Z₀,by linarith,hZ₀,c,hC,hP,hSum,
    pratt_label_mass_limit_from_l1 a L ha c hL1,?_⟩
  intro Z hZ g hgz hg
  let V := Z^B
  let F := labelCost g
  let R := prattLabelRenewalProfile F
  let J := prattLabelRenewalMean F
  let W (t : ℝ) := (R t-J t)/t
  let G (t : ℝ) := prattLabelRenewalProfile g t/t
  let C := ∑' q,g q*c q
  let α := Real.log Z/Z
  have hZ₄ := hZ₀.trans hZ
  have hZp : 0<Z := by linarith
  have hZ₁ : 1≤Z := by linarith
  have hV : Z≤V := by
    change Z≤Z^B
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ₁ hB.le
  have hVp : 0<V := hZp.trans_le hV
  have hα : 0≤α := div_nonneg (Real.log_nonneg hZ₁) hZp.le
  have hJ (t : ℝ) (ht : t∈Ioo Z V\prattLabelLogJumps) : HasDerivAt J (W t) t :=
    pratt_label_mean_derivative g hg t (hZp.trans ht.1.1) ht.2
  have hJc : ContinuousOn J (Icc Z V) :=
    (pratt_label_mean_continuousOn g hg).mono (fun t ht=>hZ₄.trans ht.1)
  have hJm : Measurable J := by
    unfold J prattLabelRenewalMean
    exact (intervalIntegral.continuous_primitive (pratt_label_profile_intervalIntegrable g hg) 0).measurable.div
      measurable_id
  have hWm : Measurable W := ((pratt_label_profile_measurable F).sub hJm).div measurable_id
  have hGm : Measurable G := (pratt_label_profile_measurable g).div measurable_id
  have hWi : IntervalIntegrable W volume Z V := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mpr
    have HC : ContinuousOn (fun t : ℝ=>A*t^(-a-1)) (uIcc Z V) :=
      continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht=>
        Or.inl (hZp.trans_le ((uIcc_of_le hV ▸ ht).1)).ne'))
    have HC' : IntervalIntegrable (fun t : ℝ=>A*t^(-a-1)) volume Z V := HC.intervalIntegrable
    refine Integrable.mono' HC'.1 hWm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ (fun t ht=>?_ )
    have htp := hZp.trans ht.1
    unfold W
    rw [Real.norm_eq_abs,abs_div,abs_of_pos htp]
    refine (div_le_div_of_nonneg_right (HA t (hZ₄.trans ht.1.le) g hg) htp.le).trans_eq ?_
    rw [Real.rpow_sub htp,Real.rpow_one]
    ring
  have hGi : IntervalIntegrable G volume Z V := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mpr
    have HC : ContinuousOn (fun t : ℝ=>10/(t^2)) (uIcc Z V) :=
      continuousOn_const.div (continuous_pow 2).continuousOn
        (fun t ht=>pow_ne_zero _ (hZp.trans_le ((uIcc_of_le hV ▸ ht).1)).ne')
    have HC' : IntervalIntegrable (fun t : ℝ=>10/t^2) volume Z V := HC.intervalIntegrable
    refine Integrable.mono' HC'.1 hGm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ (fun t ht=>?_ )
    have htp := hZp.trans ht.1
    unfold G
    rw [Real.norm_eq_abs,abs_div,abs_of_pos htp]
    exact (div_le_div_of_nonneg_right (pratt_label_renewal_root_bound g hg t htp) htp.le).trans_eq
      (by rw [div_div,pow_two])
  have HJ := integral_eq_of_hasDerivWithinAt_off_countable_of_le J W hV
    pratt_label_log_jumps_countable hJc hJ hWi
  have Hzero : J Z=0 := by
    unfold J prattLabelRenewalMean F
    have HP : (∫ t in (0:ℝ)..Z,prattLabelRenewalProfile (labelCost g) t)=0 := by
      calc
        _ = (∫ _t in (0:ℝ)..Z,(0:ℝ)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have h := (uIcc_of_le hZp.le ▸ ht).2
          exact pratt_label_sparse_profile_zero g Z t h hgz
        _ = 0 := intervalIntegral.integral_zero
    rw [HP,zero_div]
  rw [Hzero,sub_zero] at HJ
  have hComp1 : IntervalIntegrable (fun t : ℝ=>t^(-a-1)) volume Z V := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.rpow_const (fun t ht=>Or.inl (hZp.trans_le ((uIcc_of_le hV ▸ ht).1)).ne')
  have hComp2 : IntervalIntegrable (fun t : ℝ=>1/t) volume Z V :=
    (continuousOn_const.div continuousOn_id
      (fun t ht=>(hZp.trans_le ((uIcc_of_le hV ▸ ht).1)).ne')).intervalIntegrable
  let D (t : ℝ) := (K*α)*t^(-a-1)+(K/Z^5)*(1/t)
  have hDi : IntervalIntegrable D volume Z V := (hComp1.const_mul _).add (hComp2.const_mul _)
  have Hclose : |J V-(∫ t in Z..V,G t)|≤C₁*α*Z^(-a)+C₂*(Real.log Z/Z^5) := by
    rw [←HJ,←intervalIntegral.integral_sub hWi hGi,intervalIntegral.integral_of_le hV]
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_on (hWi.sub hGi).1.abs hDi.1 measurableSet_Ioc
      (fun t ht=>?_)).trans ?_
    · have ht0 := hZp.trans ht.1
      unfold W G
      rw [←sub_div,abs_div,abs_of_pos ht0]
      have H := HK Z t hZ ht.1.le ht.2 g hgz hg
      refine (div_le_div_of_nonneg_right H ht0.le).trans_eq ?_
      unfold D
      rw [Real.rpow_sub ht0,Real.rpow_one]
      ring
    · rw [←intervalIntegral.integral_of_le hV]
      unfold D
      rw [intervalIntegral.integral_add (hComp1.const_mul _) (hComp2.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        pratt_label_integral_tail_power a Z V ha hZp hV,pratt_label_integral_log_tail Z V hZp hV]
      have hLogV : Real.log V=B*Real.log Z := Real.log_rpow hZp B
      rw [hLogV]
      have H₀ : 0≤(K*α)/a*V^(-a) := by positivity
      unfold C₁ C₂
      calc
        _ = (K/a)*α*Z^(-a)+(K*(B-1))*(Real.log Z/Z^5)-(K*α)/a*V^(-a) := by ring
        _ ≤ _ := sub_le_self _ H₀
  have hMid : |C-J V|≤C₃*V^(-a) := by
    have HR := HA V (hZ₄.trans hV) g hg
    have HC := (hRep g hg).2 V (hZ₄.trans hV)
    change |R V-C|≤L*V^(-a) at HC
    rw [show C-J V=(C-R V)+(R V-J V) by ring]
    have HC' : |C-R V|≤L*V^(-a) := by rwa [abs_sub_comm]
    exact (abs_add_le _ _).trans ((add_le_add HC' HR).trans_eq (by unfold C₃; ring))
  change |C-(∫ t in Z..V,G t)|≤(C₁+C₂+C₃)*(α*Z^(-a)+Real.log Z/Z^5+V^(-a))
  rw [show C-(∫ t in Z..V,G t)=(C-J V)+(J V-(∫ t in Z..V,G t)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hMid Hclose).trans ?_)
  have h₁ : 0≤α*Z^(-a) := by positivity
  have h₂ : 0≤Real.log Z/Z^5 := div_nonneg (Real.log_nonneg hZ₁) (by positivity)
  have h₃ : 0≤V^(-a) := Real.rpow_nonneg hVp.le _
  have H₁ : C₁≤C₁+C₂+C₃ := by linarith
  have H₂ : C₂≤C₁+C₂+C₃ := by linarith
  have H₃ : C₃≤C₁+C₂+C₃ := by linarith
  calc
    _ = C₁*(α*Z^(-a))+C₂*(Real.log Z/Z^5)+C₃*V^(-a) := by ring
    _ ≤ (C₁+C₂+C₃)*(α*Z^(-a))+(C₁+C₂+C₃)*(Real.log Z/Z^5)+(C₁+C₂+C₃)*V^(-a) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right H₁ h₁) (mul_le_mul_of_nonneg_right H₂ h₂))
        (mul_le_mul_of_nonneg_right H₃ h₃)
    _ = _ := by ring

#print axioms pratt_labels_renewal_sparse_integrated
end
end Pratt
