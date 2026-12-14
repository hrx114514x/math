import Suite.PrattResumeLabelDepthLinearMeanLimit
import Suite.PrattResumeLabelDepthVarianceRMSTransfer
import Suite.PrattResumeLabelPrincipalFinal
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1450000

theorem pratt_label_depth_empirical_mean_le_rms (u : ℝ) (F : ℕ→ℂ) :
    ‖prattLabelPrimeEmpiricalMean F u‖≤prattLabelPrimeRMS F u := by
  let P := prattLabelExpPrimeCut u
  let A := ∑ p∈P,‖F p‖
  let C := ∑ p∈P,‖F p‖^2
  have hC : 0≤C := by unfold C; positivity
  have hA : 0≤A := by unfold A; positivity
  have h := pratt_label_depth_empirical_mean_norm_le_mean_norm F u
  change ‖prattLabelPrimeEmpiricalMean F u‖≤A/(P.card:ℝ) at h
  refine h.trans ?_
  change A/(P.card:ℝ)≤Real.sqrt (C/(P.card:ℝ))
  by_cases hN : P.card=0
  · simp [hN]
  have hN₀ : 0<(P.card:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq P (fun p=>‖F p‖) (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at hCS
  have hCS' : A^2≤C*(P.card:ℝ) := by simpa only [A,C,mul_one] using hCS
  refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0<(P.card:ℝ)^2)).mpr
  have he : C/(P.card:ℝ)*(P.card:ℝ)^2=C*(P.card:ℝ) := by field_simp [hN₀.ne'] <;> ring
  rw [he]
  exact hCS'

theorem pratt_labels_depth_root_mean_limit (H : PrattLabelsExternalH) :
    ∃ β₀ : ℝ,Tendsto (fun x : ℝ=>
      let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
      (∑ p∈P,prattLabelCenteredDepth p)/(P.card:ℝ)) atTop (𝓝 β₀) := by
  obtain ⟨β,hβ⟩ := pratt_labels_depth_linear_root_mean_limit H
  obtain ⟨c,hC,hP,hSum,hPos,hTc,hScalar,hL1⟩ := pratt_labels_principal_source H
  let d := ∑' q,c q
  have hd : 0<d := (hPos 2 Nat.prime_two).trans_le (hSum.le_tsum 2 (fun q _=>hC q))
  let X (u : ℝ) (p : ℕ) := (prattLabelDepthLinearRoot (Real.log u) p:ℂ)/(d:ℂ)
  let Y (p : ℕ) := (prattLabelCenteredDepth p:ℂ)
  have hSq : Tendsto (fun u=>prattLabelPrimeMeanSqNorm (fun p=>X u p-Y p) u) atTop (𝓝 0) := by
    have h := pratt_label_depth_linear_root_centering_l2 H c hTc hd
    refine h.congr' (Eventually.of_forall fun u=>?_ )
    simp only [X,Y,d,prattLabelPrimeMeanSqNorm,←Complex.ofReal_div,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,prattLabelDepthMeanSquare,sq_abs]
  have hR : Tendsto (fun u=>prattLabelPrimeRMS (fun p=>X u p-Y p) u) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hSq
  have hDiff : Tendsto (fun u=>prattLabelPrimeEmpiricalMean (X u) u-prattLabelPrimeEmpiricalMean Y u)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    filter_upwards [] with u
    rw [←pratt_label_empirical_mean_sub]
    exact pratt_label_depth_empirical_mean_le_rms u _
  have hX : Tendsto (fun u=>prattLabelPrimeEmpiricalMean (X u) u) atTop (𝓝 (β/(d:ℂ))) := by
    refine (hβ.div_const (d:ℂ)).congr' ?_
    filter_upwards [] with u
    unfold X prattLabelDepthLinearRootMean prattLabelPrimeEmpiricalMean
    rw [←Finset.sum_div,div_div,div_div,mul_comm (d:ℂ)]
  have hY : Tendsto (fun u=>prattLabelPrimeEmpiricalMean Y u) atTop (𝓝 (β/(d:ℂ))) := by
    simpa only [sub_zero,sub_sub_cancel] using hX.sub hDiff
  have hR := (Complex.continuous_re.tendsto _).comp hY
  refine ⟨(β/(d:ℂ)).re,(hR.comp Real.tendsto_log_atTop).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp only [Function.comp_apply,prattLabelPrimeEmpiricalMean,prattLabelExpPrimeCut,Y]
  rw [Real.exp_log hx,←Complex.ofReal_sum,←Complex.ofReal_div,Complex.ofReal_re]

#print axioms pratt_labels_depth_root_mean_limit
end
end Pratt
