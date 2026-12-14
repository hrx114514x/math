import Suite.PrattResumeLabelDepthConditionalPNT
import Suite.PrattResumeLabelDepthMarginalRate
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_depth_log_normalization_power (u : ℝ) (hu : 1≤u) :
    (2*Real.log u+6)/u≤10*u^(-(2/5:ℝ)) := by
  have hU : 0<u := by linarith
  have hS : 1≤Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
  have hS' : 0<Real.sqrt u := by linarith
  have hL := Real.log_le_sub_one_of_pos hS'
  rw [Real.sqrt_eq_rpow,Real.log_rpow hU] at hL
  have h₂ : 2*Real.log u+6≤10*Real.sqrt u := by
    rw [Real.sqrt_eq_rpow] at hS ⊢
    linarith
  refine (div_le_div_of_nonneg_right h₂ hU.le).trans ?_
  rw [mul_div_assoc,Real.sqrt_eq_rpow,show u^(1/2:ℝ)/u=u^(-(1/2:ℝ)) by
    rw [show (-(1/2):ℝ)=1/2-1 by norm_num,Real.rpow_sub hU,Real.rpow_one]
  ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) (by norm_num)

theorem pratt_labels_depth_prime_normalization_rate (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      |u*Real.exp (-u)*((prattLabelExpPrimeCut u).card:ℝ)-1|≤K*u^(-(2/5:ℝ)) := by
  obtain ⟨c,hC,hSupp,hSum,hStrict,hTc,hScalar,hAbs⟩:=pratt_labels_principal_source H
  let c₁ := ∑' q,c q
  let g : ℕ→ℝ := fun _=>1
  let G := prattLabelDepthGenerating 1 g
  let N (u : ℝ) : ℝ := (prattLabelExpPrimeCut u).card
  let A (u : ℝ) : ℂ := (∑ p∈prattLabelExpPrimeCut u,G p/(Real.log (p:ℝ):ℂ))/(N u:ℂ)
  let J (u : ℝ) : ℂ := (∑ p∈prattLabelExpPrimeCut u,G p/(u:ℂ))/(N u:ℂ)
  let τ (u : ℝ) := u*Real.exp (-u)*N u
  let B := 2/Real.log 2
  have hB : 0≤B := by unfold B; positivity
  have hc₁ : 0<c₁ := (hStrict 2 Nat.prime_two).trans_le (hSum.le_tsum 2 (fun q hq=>hC q))
  have hg : ∀ q,q.Prime→|g q|≤1 := by intros; norm_num [g]
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound 1 (by norm_num) g hg q hq).trans
      (pratt_label_vertices_log_upper q hq)
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_marginal_rate H c hTc g hg
  obtain ⟨L,hL,HL⟩:=pratt_labels_depth_generating_mean_near_arc H (2/5) (by norm_num) (by norm_num)
  have hCoeff : prattLabelDepthLeadingCoefficient 1 G=(c₁:ℂ) := by
    simpa only [G,g,one_mul,c₁] using pratt_labels_depth_leading_coefficient_at_one H c hTc g hg
  have hA : ∀ᶠ u : ℝ in atTop,‖A u-(c₁:ℂ)‖≤K*u^(-(2/5:ℝ)) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually HK,pratt_labels_prime_count_real_lower H,
      eventually_ge_atTop (1:ℝ)] with u HK hPc hu
    let P := prattLabelExpPrimeCut u
    have hN₀ : 0<N u := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hPc
    have hNC : (N u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hN₀.ne'
    let b (q : ℕ) : ℝ := labelCost g q/Real.log (q:ℝ)-c₁
    have hId : A u-(c₁:ℂ)=(∑ p∈P,(b p:ℂ))/(N u:ℂ) := by
      unfold A b
      simp only [Complex.ofReal_sub,Complex.ofReal_div,G,pratt_label_depth_generating_one]
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      change (∑ p∈P,(labelCost g p:ℂ)/(Real.log (p:ℝ):ℂ))/(N u:ℂ)-(c₁:ℂ)=
        ((∑ p∈P,(labelCost g p:ℂ)/(Real.log (p:ℝ):ℂ))-(N u:ℂ)*(c₁:ℂ))/(N u:ℂ)
      field_simp [hNC]
      <;> ring
    rw [hId,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN₀]
    have hD : ‖∑ p∈P,(b p:ℂ)‖≤∑ p∈P,|b p| := by
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl (fun p hp=>by rw [Complex.norm_real,Real.norm_eq_abs])
    refine (div_le_div_of_nonneg_right hD hN₀.le).trans ?_
    simpa only [Real.log_exp,b,g,c₁,one_mul,P,N,prattLabelExpPrimeCut] using HK
  have hAJ : ∀ᶠ u : ℝ in atTop,‖J u-A u‖≤(10*B)*u^(-(2/5:ℝ)) := by
    filter_upwards [pratt_label_depth_actual_normalization_replace H B hB,
      eventually_ge_atTop (1:ℝ)] with u hu hU
    let P := prattLabelExpPrimeCut u
    have hId : J u-A u=(∑ p∈P,(G p/(u:ℂ)-G p/(Real.log (p:ℝ):ℂ)))/(N u:ℂ) := by
      unfold J A; rw [Finset.sum_sub_distrib,sub_div]
    rw [hId,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    have h := hu G hG
    have h₂ : B*(2*Real.log u+6)/u≤(10*B)*u^(-(2/5:ℝ)) :=
      (show B*(2*Real.log u+6)/u=B*((2*Real.log u+6)/u) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (pratt_label_depth_log_normalization_power u hU) hB).trans_eq (by ring))
    have hh : (∑ p∈P,‖G p/(u:ℂ)-G p/(Real.log (p:ℝ):ℂ)‖)/(N u)≤B*(2*Real.log u+6)/u := by
      simpa only [P,N,norm_sub_rev] using h
    exact hh.trans h₂
  have hJ : ∀ᶠ u : ℝ in atTop,‖J u-(c₁:ℂ)‖≤(10*B+K)*u^(-(2/5:ℝ)) := by
    filter_upwards [hA,hAJ] with u hA hAJ
    rw [show J u-(c₁:ℂ)=(J u-A u)+(A u-(c₁:ℂ)) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hAJ hA).trans_eq (by ring))
  have hJt : Tendsto J atTop (𝓝 (c₁:ℂ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) hJ ?_
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).const_mul (10*B+K)
  have hR : ∀ᶠ u : ℝ in atTop,‖prattLabelDepthMean G u-(c₁:ℂ)‖≤L*u^(-(2/5:ℝ)) := by
    filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
    have hLocal := (HL u hu 1 (by norm_num) (by norm_num) g hg).2
    change ‖prattLabelDepthMean G u-1*prattLabelDepthLeadingCoefficient 1 G*
      prattLabelDepthFactor (1-1) u‖≤_ at hLocal
    simpa only [hCoeff,prattLabelDepthFactor,sub_self,zero_mul,Complex.exp_zero,one_mul,mul_one] using hLocal
  have hJN : ∀ᶠ u : ℝ in atTop,c₁/2≤‖J u‖ := by
    have H := hJt.norm
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc₁] at H
    exact H.eventually (eventually_ge_nhds (by linarith))
  refine ⟨(L+10*B+K)/(c₁/2),by positivity,?_⟩
  filter_upwards [hJ,hR,hJN,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)]
    with u HJ HR HN huN hu
  let P := prattLabelExpPrimeCut u
  let S := ∑ p∈P,G p
  have hu₀ : 0<u := by linarith
  have hN₀ : 0<N u := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le huN
  have hEq : prattLabelDepthMean G u=(τ u:ℂ)*J u := by
    have hJS : J u=(S/(u:ℂ))/(N u:ℂ) := by unfold J S P; simp only [Finset.sum_div]
    rw [hJS]
    change ((Real.exp (-u):ℂ)*S)=((u*Real.exp (-u)*N u:ℝ):ℂ)*((S/(u:ℂ))/(N u:ℂ))
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hu₀.ne',Complex.ofReal_ne_zero.mpr hN₀.ne']
    ring
  have hE : |τ u-1| *‖J u‖≤(L+10*B+K)*u^(-(2/5:ℝ)) := by
    have H : ‖prattLabelDepthMean G u-J u‖≤(L+10*B+K)*u^(-(2/5:ℝ)) := by
      rw [show prattLabelDepthMean G u-J u=(prattLabelDepthMean G u-(c₁:ℂ))-(J u-(c₁:ℂ)) by ring]
      exact (norm_sub_le _ _).trans ((add_le_add HR HJ).trans_eq (by ring))
    rw [hEq,show (τ u:ℂ)*J u-J u=((τ u:ℂ)-1)*J u by ring,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
    exact H
  exact ((le_div_iff₀ (show 0<c₁/2 by positivity)).mpr
    ((mul_le_mul_of_nonneg_left HN (abs_nonneg _)).trans hE)).trans_eq (by ring)

#print axioms pratt_labels_depth_prime_normalization_rate
end
end Pratt
