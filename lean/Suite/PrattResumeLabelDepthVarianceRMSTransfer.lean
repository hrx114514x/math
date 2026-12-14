import Suite.PrattResumeLabelDepthRMSTriangle
import Suite.PrattResumeLabelDepthEmpiricalCovAlgebra
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1300000

def prattLabelEmpiricalCenter (F : ℕ→ℂ) (u : ℝ) (p : ℕ) : ℂ :=
  F p-prattLabelPrimeEmpiricalMean F u

theorem pratt_label_empirical_mean_conj (F : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalMean (fun p=>star (F p)) u=star (prattLabelPrimeEmpiricalMean F u) := by
  unfold prattLabelPrimeEmpiricalMean
  change _=starRingEnd ℂ _
  have h := Complex.conj_ofReal ((prattLabelExpPrimeCut u).card:ℝ)
  rw [map_div₀,map_sum,h]
  rfl

theorem pratt_label_empirical_mean_const (a : ℂ) (u : ℝ)
    (hN : (prattLabelExpPrimeCut u).card≠0) :
    prattLabelPrimeEmpiricalMean (fun _=>a) u=a := by
  unfold prattLabelPrimeEmpiricalMean
  have hN' : (((prattLabelExpPrimeCut u).card:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast hN)
  rw [Finset.sum_const,nsmul_eq_mul,Complex.ofReal_natCast] at *
  exact mul_div_cancel_left₀ _ hN'

theorem pratt_label_empirical_mean_sqnorm_coe (F : ℕ→ℂ) (u : ℝ) :
    (prattLabelPrimeMeanSqNorm F u:ℂ)=
      prattLabelPrimeEmpiricalMean (fun p=>F p*star (F p)) u := by
  unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare prattLabelPrimeEmpiricalMean
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  change ((‖F p‖^2:ℝ):ℂ)=F p*star (F p)
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem pratt_label_empirical_cov_centered_square (F : ℕ→ℂ) (u : ℝ)
    (hN : (prattLabelExpPrimeCut u).card≠0) :
    (prattLabelPrimeMeanSqNorm (prattLabelEmpiricalCenter F u) u:ℂ)=
       prattLabelPrimeEmpiricalCov F F u := by
  rw [pratt_label_empirical_mean_sqnorm_coe]
  let M := prattLabelPrimeEmpiricalMean F u
  change prattLabelPrimeEmpiricalMean (fun p=>(F p-M)*star (F p-M)) u=
     prattLabelPrimeEmpiricalMean (fun p=>F p*star (F p)) u-M*star M
  simp_rw [show ∀ p,(F p-M)*star (F p-M)=
    F p*star (F p)-star M*F p-(M*star (F p)-M*star M) by intros; rw [star_sub]; ring]
  rw [pratt_label_empirical_mean_sub,pratt_label_empirical_mean_sub,pratt_label_empirical_mean_sub,
    pratt_label_empirical_mean_mul,pratt_label_empirical_mean_mul,
    pratt_label_empirical_mean_conj,pratt_label_empirical_mean_const _ _ hN]
  unfold M
  ring

theorem pratt_label_empirical_center_norm_contracts (F : ℕ→ℂ) (u : ℝ)
    (hN : (prattLabelExpPrimeCut u).card≠0) :
    prattLabelPrimeRMS (prattLabelEmpiricalCenter F u) u≤prattLabelPrimeRMS F u := by
  have H := congrArg Complex.re (pratt_label_empirical_cov_centered_square F u hN)
  rw [Complex.ofReal_re,prattLabelPrimeEmpiricalCov,←pratt_label_empirical_mean_sqnorm_coe,
    Complex.sub_re,Complex.ofReal_re,Complex.star_def,Complex.mul_conj,Complex.ofReal_re] at H
  unfold prattLabelPrimeRMS
  rw [H]
  exact Real.sqrt_le_sqrt (sub_le_self _ (Complex.normSq_nonneg _))

theorem pratt_label_empirical_center_rms_stable (F G : ℕ→ℂ) (u : ℝ)
    (hN : (prattLabelExpPrimeCut u).card≠0) :
    |prattLabelPrimeRMS (prattLabelEmpiricalCenter F u) u-
      prattLabelPrimeRMS (prattLabelEmpiricalCenter G u) u|≤prattLabelPrimeRMS (fun p=>F p-G p) u := by
  have H := pratt_label_prime_rms_reverse_triangle (prattLabelEmpiricalCenter F u)
    (prattLabelEmpiricalCenter G u) u
  have he : (fun p=>prattLabelEmpiricalCenter F u p-prattLabelEmpiricalCenter G u p)=
      prattLabelEmpiricalCenter (fun p=>F p-G p) u := by
    funext p
    unfold prattLabelEmpiricalCenter
    rw [pratt_label_empirical_mean_sub]
    ring
  rw [he] at H
  exact H.trans (pratt_label_empirical_center_norm_contracts _ _ hN)

theorem pratt_labels_depth_empirical_variance_l2_transfer (H : PrattLabelsExternalH)
    (F G : ℝ→ℕ→ℂ) (v : ℝ)
    (hL : Tendsto (fun u=>prattLabelPrimeMeanSqNorm (fun p=>F u p-G u p) u) atTop (𝓝 0))
    (hV : Tendsto (fun u=>prattLabelPrimeEmpiricalCov (F u) (F u) u) atTop (𝓝 (v:ℂ))) :
    Tendsto (fun u=>prattLabelPrimeEmpiricalCov (G u) (G u) u) atTop (𝓝 (v:ℂ)) := by
  have hN : ∀ᶠ u : ℝ in atTop,(prattLabelExpPrimeCut u).card≠0 := by
    filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hC hu
    intro he
    rw [he,Nat.cast_zero] at hC
    have hu₀ : 0<u := by linarith
    exact (not_le_of_gt (by positivity : 0<Real.exp u/(6*u))) hC
  have hR : Tendsto (fun u=>prattLabelPrimeMeanSqNorm (prattLabelEmpiricalCenter (F u) u) u)
      atTop (𝓝 v) := by
    have hE := (Complex.continuous_re.tendsto (v:ℂ)).comp hV
    rw [Complex.ofReal_re] at hE
    refine hE.congr' ?_
    filter_upwards [hN] with u hu
    have h := congrArg Complex.re (pratt_label_empirical_cov_centered_square (F u) u hu)
    simpa only [Complex.ofReal_re,Function.comp_apply] using h.symm
  have hFR : Tendsto (fun u=>prattLabelPrimeRMS (prattLabelEmpiricalCenter (F u) u) u) atTop (𝓝 (Real.sqrt v)) :=
    (Real.continuous_sqrt.tendsto v).comp hR
  have hError : Tendsto (fun u=>prattLabelPrimeRMS (fun p=>F u p-G u p) u) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hL
    simpa only [Real.sqrt_zero] using h
  have hT : Tendsto (fun u=>prattLabelPrimeRMS (prattLabelEmpiricalCenter (G u) u) u) atTop (𝓝 (Real.sqrt v)) := by
    have hD : Tendsto (fun u=>prattLabelPrimeRMS (prattLabelEmpiricalCenter (G u) u) u-
        prattLabelPrimeRMS (prattLabelEmpiricalCenter (F u) u) u) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hError
        (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
      filter_upwards [hN] with u hu
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact pratt_label_empirical_center_rms_stable (F u) (G u) u hu
    have h := hD.add hFR
    simpa only [zero_add,sub_add_cancel] using h
  have hv : 0≤v := ge_of_tendsto' hR (by intros; unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare; positivity)
  have hP := hT.pow 2
  rw [Real.sq_sqrt hv] at hP
  have hG := (Complex.continuous_ofReal.tendsto v).comp hP
  refine hG.congr' ?_
  filter_upwards [hN] with u hu
  change (((prattLabelPrimeRMS (prattLabelEmpiricalCenter (G u) u) u)^2:ℝ):ℂ)=_
  rw [prattLabelPrimeRMS,Real.sq_sqrt (by unfold prattLabelPrimeMeanSqNorm prattLabelDepthMeanSquare; positivity)]
  exact pratt_label_empirical_cov_centered_square (G u) u hu

#print axioms pratt_labels_depth_empirical_variance_l2_transfer
end
end Pratt
