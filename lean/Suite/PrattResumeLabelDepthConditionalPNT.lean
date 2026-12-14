import Suite.PrattResumeLabelDepthPrimeNormReplace
import Suite.PrattResumeLabelDepthCoefficientAtOne
import Suite.PrattResumeLabelPrincipalFinal
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- The prime-count normalization used in the depth chapter follows from
the same H: compare the two independently established first moments of
the positive, actual unit label profile. No additional PNT input. -/
theorem pratt_labels_conditional_prime_normalization (H : PrattLabelsExternalH) :
    Tendsto (fun u : ℝ=>u*Real.exp (-u)*((prattLabelExpPrimeCut u).card:ℝ)) atTop (𝓝 1) := by
  obtain ⟨c,hC,hSupp,hSum,hStrict,hTc,hScalar,hAbs⟩:=pratt_labels_principal_source H
  let c₁ := ∑' q,c q
  let g : ℕ→ℝ := fun _=>1
  let G := prattLabelDepthGenerating 1 g
  let N (u : ℝ) : ℝ := (prattLabelExpPrimeCut u).card
  let A (u : ℝ) : ℂ := (∑ p∈prattLabelExpPrimeCut u,G p/(Real.log (p:ℝ):ℂ))/(N u:ℂ)
  let J (u : ℝ) : ℂ := (∑ p∈prattLabelExpPrimeCut u,G p/(u:ℂ))/(N u:ℂ)
  have hc₁ : 0<c₁ := (hStrict 2 Nat.prime_two).trans_le
    (hSum.le_tsum 2 (fun q hq=>hC q))
  have hg : ∀ q,q.Prime→|g q|≤1 := by intros; norm_num [g]
  obtain ⟨K,hK,HK⟩:=(hScalar (1/2) (by norm_num)).1
  have hRaw : ∀ᶠ u : ℝ in atTop,
      (∑ p∈prattLabelExpPrimeCut u,|labelCost g p/Real.log (p:ℝ)-c₁|^2)/(N u)≤K*u^(-(1/2:ℝ)) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually HK] with u hu
    have HV := hu g hg
    simpa only [Real.log_exp,prattLabelExpPrimeCut,N,g,one_mul,show (-1:ℝ)+1/2= -(1/2:ℝ) by norm_num,c₁] using HV
  have hAbsMean := pratt_label_signed_total_mean_decay H c K hK hRaw
  have hA : Tendsto A atTop (𝓝 (c₁:ℂ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hAbsMean
    filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with u huN hu hlog
    let P := prattLabelExpPrimeCut u
    have hN₀ : 0<N u := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le huN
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
    exact (div_le_div_of_nonneg_right hD hN₀.le).trans
      (le_mul_of_one_le_left (div_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hN₀.le) hlog)
  let B := 2/Real.log 2
  have hB : 0≤B := by unfold B; positivity
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound 1 (by norm_num) g hg q hq).trans
      (pratt_label_vertices_log_upper q hq)
  have hAJ : Tendsto (fun u=>J u-A u) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hLimit : Tendsto (fun u : ℝ=>B*(2*Real.log u+6)/u) atTop (𝓝 0) := by
      have hL : Tendsto (fun u : ℝ=>Real.log u/u) atTop (𝓝 0) := by
        simpa only [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
      have hC : Tendsto (fun u : ℝ=>6/u) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (6:ℝ)
      have hT := (((hL.const_mul (2:ℝ)).add hC).const_mul B)
      simpa only [mul_zero,zero_add,add_div,mul_div_assoc] using hT
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hLimit
    filter_upwards [pratt_label_depth_actual_normalization_replace H B hB] with u hu
    let P := prattLabelExpPrimeCut u
    rw [sub_zero,show J u-A u=(∑ p∈P,(G p/(u:ℂ)-G p/(Real.log (p:ℝ):ℂ)))/(N u:ℂ) by
      unfold J A
      rw [Finset.sum_sub_distrib,sub_div]]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    simpa only [norm_sub_rev] using hu G hG
  have hJ : Tendsto J atTop (𝓝 (c₁:ℂ)) := by
    have hT := hAJ.add hA
    simpa only [sub_add_cancel,zero_add] using hT
  have hRoot : Tendsto (prattLabelDepthMean G) atTop (𝓝 (c₁:ℂ)) := by
    have hCoeff : prattLabelDepthLeadingCoefficient 1 G=(c₁:ℂ) := by
      simpa only [G,g,one_mul,c₁] using
        pratt_labels_depth_leading_coefficient_at_one H c hTc g hg
    obtain ⟨M,hM,HM⟩:=pratt_labels_depth_generating_mean_near_arc H (2/5) (by norm_num) (by norm_num)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hD : Tendsto (fun u : ℝ=>M*u^(-(2/5:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).const_mul M
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hD
    filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
    have hLocal := (HM u hu 1 (by norm_num) (by norm_num) g hg).2
    change ‖prattLabelDepthMean G u-1*prattLabelDepthLeadingCoefficient 1 G*
      prattLabelDepthFactor (1-1) u‖≤_ at hLocal
    simpa only [hCoeff,prattLabelDepthFactor,sub_self,zero_mul,Complex.exp_zero,one_mul,mul_one] using hLocal
  have hc₀ : (c₁:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc₁.ne'
  have hRatio := hRoot.div hJ hc₀
  rw [div_self hc₀] at hRatio
  have hLimit := Complex.continuous_re.continuousAt.tendsto.comp hRatio
  change Tendsto (fun u : ℝ=>(prattLabelDepthMean G u/J u).re) atTop (𝓝 1) at hLimit
  refine hLimit.congr' ?_
  have hJNe : ∀ᶠ u : ℝ in atTop,J u≠0 := hJ.eventually (isOpen_ne.mem_nhds hc₀)
  filter_upwards [hJNe,eventually_ge_atTop (1:ℝ),pratt_labels_prime_count_real_lower H] with u hJn hu hN
  let P := prattLabelExpPrimeCut u
  let S := ∑ p∈P,G p
  have hu₀ : 0<u := by linarith
  have huC := Complex.ofReal_ne_zero.mpr hu₀.ne'
  have hNP : 0<N u := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
  have hNC := Complex.ofReal_ne_zero.mpr hNP.ne'
  have hJS : J u=(S/(u:ℂ))/(N u:ℂ) := by unfold J S P; simp only [Finset.sum_div]
  have hS : S≠0 := by intro hh; apply hJn; simp only [hJS,hh,zero_div]
  have hE : prattLabelDepthMean G u/J u=((u*Real.exp (-u)*N u:ℝ):ℂ) := by
    rw [hJS]
    unfold prattLabelDepthMean
    change ((Real.exp (-u):ℂ)*S)/((S/(u:ℂ))/(N u:ℂ))=_
    push_cast
    field_simp [huC,hNC,hS]
    ring
  rw [hE,Complex.ofReal_re]

#print axioms pratt_labels_conditional_prime_normalization
end
end Pratt
