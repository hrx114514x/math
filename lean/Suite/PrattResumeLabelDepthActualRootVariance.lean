import Suite.PrattResumeLabelDepthPhaseQuotientVarianceLimit
import Suite.PrattResumeLabelDepthVarianceRMSTransfer
import Suite.PrattResumeLabelPrincipalFinal
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1550000

theorem pratt_label_depth_complex_mean_sq_add_le (u : ℝ) (F G : ℕ→ℂ) :
    prattLabelPrimeMeanSqNorm (fun p=>F p+G p) u≤
      2*(prattLabelPrimeMeanSqNorm F u+prattLabelPrimeMeanSqNorm G u) := by
  exact (pratt_label_depth_mean_square_mono u _ _ (fun p _=>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F p) (G p)) 2)).trans
    (pratt_label_depth_mean_square_add_le u (fun p=>‖F p‖) (fun p=>‖G p‖))

theorem pratt_label_depth_complex_mean_sq_smul (u : ℝ) (a : ℂ) (F : ℕ→ℂ) :
    prattLabelPrimeMeanSqNorm (fun p=>a*F p) u=‖a‖^2*prattLabelPrimeMeanSqNorm F u := by
  unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare
  simp_rw [norm_mul,mul_pow,←Finset.mul_sum,mul_div_assoc]

/-- Under H, the literal empirical variance of the actual mean Pratt vertex depth,
centered at log log p, tends to its stated nonzero constant. -/
theorem pratt_labels_depth_root_variance_limit (H : PrattLabelsExternalH) :
    Tendsto (fun x : ℝ=>
      let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
      let m := (∑ p∈P,prattLabelCenteredDepth p)/(P.card:ℝ)
      (∑ p∈P,(prattLabelCenteredDepth p-m)^2)/(P.card:ℝ)) atTop
      (𝓝 (2-Real.pi^2/6)) := by
  obtain ⟨c,hC,hP,hSum,hPos,hTc,hScalar,hL1⟩:=pratt_labels_principal_source H
  let d := ∑' q,c q
  have hd : 0<d := (hPos 2 Nat.prime_two).trans_le (hSum.le_tsum 2 (fun q _=>hC q))
  let Q (u : ℝ) := prattLabelDepthCenteredPhaseQuotient (Real.log u) (prattLabelDepthPhaseStep u)
  let F (u : ℝ) (p : ℕ) := (Q u p)/(d:ℂ)
  let X (u : ℝ) (p : ℕ) := prattLabelDepthLinearRoot (Real.log u) p
  let Y (_ : ℝ) (p : ℕ) := (prattLabelCenteredDepth p:ℂ)
  let v := 2-Real.pi^2/6
  have hA : Tendsto (fun u=>prattLabelPrimeMeanSqNorm (fun p=>(Q u p-(X u p:ℂ))/(d:ℂ)) u)
      atTop (𝓝 0) := by
    have h := (pratt_label_depth_phase_linear_error_l2 H).const_mul (‖((d:ℂ)⁻¹)‖^2)
    simp only [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun u=>?_ )
    simp only [Q,X,prattLabelDepthPhaseStep,div_eq_mul_inv,mul_comm _ ((d:ℂ)⁻¹)]
    rw [pratt_label_depth_complex_mean_sq_smul]
  have hB : Tendsto (fun u=>prattLabelPrimeMeanSqNorm (fun p=>(X u p:ℂ)/(d:ℂ)-Y u p) u)
      atTop (𝓝 0) := by
    have h := pratt_label_depth_linear_root_centering_l2 H c hTc hd
    refine h.congr' (Eventually.of_forall fun u=>?_ )
    simp only [X,Y,d,prattLabelPrimeMeanSqNorm,←Complex.ofReal_div,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,prattLabelDepthMeanSquare,sq_abs]
  have hErr : Tendsto (fun u=>prattLabelPrimeMeanSqNorm (fun p=>F u p-Y u p) u) atTop (𝓝 0) := by
    have h := (hA.add hB).const_mul (2:ℝ)
    simp only [add_zero,mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun u=>by unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare; positivity) ?_
    filter_upwards [] with u
    have he (p : ℕ) : F u p-Y u p=((Q u p-(X u p:ℂ))/(d:ℂ))+((X u p:ℂ)/(d:ℂ)-Y u p) := by
      unfold F
      rw [sub_div]
      ring
    simp_rw [he]
    exact pratt_label_depth_complex_mean_sq_add_le u _ _
  have hVarQ := pratt_labels_depth_phase_quotient_variance_limit H c hTc
  have hF : Tendsto (fun u=>prattLabelPrimeEmpiricalCov (F u) (F u) u) atTop (𝓝 (v:ℂ)) := by
    have h := hVarQ.const_mul (((d:ℂ)⁻¹)^2)
    change Tendsto _ atTop (𝓝 (((d:ℂ)⁻¹)^2*((d:ℂ)^2*(v:ℂ)))) at h
    have hdC : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have he : ((d:ℂ)⁻¹)^2*((d:ℂ)^2*(v:ℂ))=(v:ℂ) := by field_simp [hdC]
    rw [he] at h
    refine h.congr' (Eventually.of_forall fun u=>?_ )
    unfold F
    simp_rw [div_eq_mul_inv,mul_comm _ ((d:ℂ)⁻¹)]
    rw [pratt_label_empirical_cov_mul_left,pratt_label_empirical_cov_mul_right,Complex.star_def,
      map_inv₀,Complex.conj_ofReal]
    change ((d:ℂ)⁻¹)^2*prattLabelPrimeEmpiricalCov (Q u) (Q u) u=_
    ring
  have hY := pratt_labels_depth_empirical_variance_l2_transfer H F Y v hErr hF
  have hN : ∀ᶠ u : ℝ in atTop,(prattLabelExpPrimeCut u).card≠0 := by
    filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hC hu
    intro he
    rw [he,Nat.cast_zero] at hC
    have hu₀ : 0<u := by linarith
    exact (not_le_of_gt (by positivity : 0<Real.exp u/(6*u))) hC
  have hReal := (Complex.continuous_re.tendsto (v:ℂ)).comp hY
  rw [Complex.ofReal_re] at hReal
  have hExp : Tendsto (fun u : ℝ=>
      let P := prattLabelExpPrimeCut u
      let m := (∑ p∈P,prattLabelCenteredDepth p)/(P.card:ℝ)
      (∑ p∈P,(prattLabelCenteredDepth p-m)^2)/(P.card:ℝ)) atTop (𝓝 v) := by
    refine hReal.congr' ?_
    filter_upwards [hN] with u hu
    have he := congrArg Complex.re (pratt_label_empirical_cov_centered_square (Y u) u hu)
    rw [Complex.ofReal_re] at he
    have hMu : prattLabelPrimeEmpiricalMean (Y u) u=
        ((∑ p∈prattLabelExpPrimeCut u,prattLabelCenteredDepth p)/((prattLabelExpPrimeCut u).card:ℝ):ℝ) := by
      unfold prattLabelPrimeEmpiricalMean Y
      rw [Complex.ofReal_div,Complex.ofReal_sum]
    dsimp only [Function.comp_apply]
    rw [←he]
    unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare prattLabelEmpiricalCenter
    simp only [hMu,Y,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (hExp.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp only [Function.comp_apply,prattLabelExpPrimeCut]
  rw [Real.exp_log hx]

#print axioms pratt_labels_depth_root_variance_limit
end
end Pratt
