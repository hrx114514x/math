import Suite.PrattResumeLabelDepthGEMMarkedHalfTest
import Suite.PrattResumeLabelDepthPrimePrefixExpectation
import Suite.PrattResumeLabelDepthActualConditionalMarks
import Suite.PrattResumeLabelDepthOrderedSamplingSubprob
import Suite.PrattResumeLabelDepthActualClusterContractionEndpoint
import Suite.PrattResumeGEMTranslateMoments
namespace Pratt
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_actual_prime_cluster_half_contraction
    (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (M : ProbabilityMeasure ℝ)
    (iM : Integrable id (M : Measure ℝ))
    (fix : (prattGEMMarkedProduct (M : Measure ℝ)).map prattGEMValue=(M : Measure ℝ)) :
    let B := prattLabelNormalizedPathLength (∑' q,c q)
    let L := PrattRootMarkLimitSet B
    ∀ D : ℝ,0≤D → (∀ η∈L,PrattSmoothLawBound η M D) →
      ∀ η∈L,PrattSmoothLawBound η M ((1/2:ℝ)*D) := by
  dsimp only
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  intro D hD hL η hη F
  obtain ⟨s,hs,hη⟩ := hη
  obtain ⟨m,hm,ν,hν⟩ := pratt_labels_depth_marked_law_subsequence H c hTc hc s hs
  let u := s ∘ m
  have hu : Tendsto u atTop atTop := hs.comp hm.tendsto_atTop
  have hη' : Tendsto (prattActualRootMarkLaw B ∘ u) atTop (𝓝 η) :=
    hη.comp hm.tendsto_atTop
  have hν' : Tendsto (prattLabelNormalizedMarkedLaw B ∘ u) atTop (𝓝 ν) := hν
  have hCDF := pratt_label_marked_limit_first_marginal_cdf B u hu ν hν'
  obtain ⟨K,hK,hQ⟩ := pratt_labels_depth_marked_second_moment_tight H c hTc hc
  have hFib := pratt_label_actual_conditional_mark_test H B K hK.le
    (hQ.mono (fun _ h=>h.1)) u hu ν hν' M D hD hL F
  have hRows (k : ℕ) : ∀ᶠ n in atTop,
      let Q := prattLabelExpPrimeCut (u n)
      let T := prattLabelActualDistinctSamples (u n) k
      0<Q.card ∧ (∀ p∈Q,∀ f∈T p,0≤prattLabelTupleSamplingWeight (u n) f) ∧
      (∀ p∈Q,(∑ f∈T p,prattLabelTupleSamplingWeight (u n) f)≤1) := by
    filter_upwards [hu.eventually (pratt_labels_prime_count_real_lower H),
      hu.eventually (eventually_ge_atTop (4:ℝ))] with n hN hn
    have h0 : 0<u n := by linarith
    have hP : (0:ℝ)<(prattLabelExpPrimeCut (u n)).card :=
      (show (0:ℝ)<Real.exp (u n)/(6*u n) by positivity).trans_le hN
    exact ⟨by exact_mod_cast hP, (fun p hp => (pratt_label_depth_actual_ordered_sampling_subprob (u n) h0 p hp k).1),
      (fun p hp => (pratt_label_depth_actual_ordered_sampling_subprob (u n) h0 p hp k).2)⟩
  let ζ (k : ℕ) := prattLabelGEMMarkedFiniteLaw k ν
  have hWeak (k : ℕ) (G : (Fin k→PrattMarkSpace)→ᵇℝ) :
      Tendsto (fun n=>prattLabelUncutMarkedSamplingMean B k (u n) G) atTop
        (𝓝 (∫ x,G x ∂ζ k)) :=
    pratt_label_actual_uncut_finite_sample_limit H B u hu ν hν' k (ζ k)
      (pratt_label_GEM_marked_finite_tilt k ν hCDF)
      (pratt_label_GEM_marked_finite_support k ν hCDF) (hRows k) G
  let Fc := prattSmoothBundled F
  let L (k : ℕ) := ∫ x,Fc (prattLabelObservedMarkValue k x) ∂ζ k
  have hMass (k : ℕ) : Tendsto (fun n=>prattLabelActualSampleMass k (u n)) atTop (𝓝 1) := by
    have hW := hWeak k (1 : (Fin k → PrattMarkSpace) →ᵇ ℝ)
    have he : (∫ x, (1 : (Fin k → PrattMarkSpace) →ᵇ ℝ) x ∂ζ k) = 1 := by
      simp
    rw [he] at hW
    apply hW.congr'
    apply Eventually.of_forall
    intro n
    simp only [prattLabelUncutMarkedSamplingMean,prattLabelActualSampleMass,
      prattLabelActualDistinctSamples,BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one]
  have hValue (k : ℕ) : Tendsto (fun n=>prattLabelActualSampleFullMean B k (u n) F.f) atTop (𝓝 (L k)) := by
    apply (hWeak k (prattLabelObservedMarkBCF k Fc)).congr'
    filter_upwards [hu.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    exact (pratt_label_actual_uncut_value_eq B k (u n) hn Fc).symm
  have hRes (k : ℕ) : Tendsto (fun n=>prattLabelActualSampleResidual k (u n)) atTop (𝓝 ((1/2:ℝ)^k)) := by
    have h := hWeak k (prattLabelSampleResidualBCF k)
    have he : (∫ x,prattLabelSampleResidualBCF k x ∂ζ k)=(1/2:ℝ)^k := by
      rw [pratt_label_GEM_marked_finite_integral]
      refine (integral_congr_ae ?_).trans (pratt_label_GEM_mass_expected_residual k)
      apply Eventually.of_forall
      intro v
      change (∫ z, (1-∑ i,(v i).val) ∂Measure.pi (fun i : Fin k=>prattLabelClosedMarkedKernel ν (v i)))=_
      simp
    rw [he] at h
    apply h.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    exact (pratt_label_actual_uncut_residual_eq B k (u n) hn).symm
  have hR₀ : Tendsto (fun k : ℕ=>(1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLA := pratt_label_actual_root_prefix_expectations H c hTc hc u hu η F L
    (fun k=>(1/2:ℝ)^k) hη' hRows hMass hValue hRes hR₀
  have exactBound := pratt_label_GEM_marked_half_test ν M iM fix F _ D hD hFib hLA
  simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm D] using exactBound

theorem pratt_labels_actual_mean_depth_original_limit (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (β : ℝ)
    (hβ : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β)) :
    ∃ M : ProbabilityMeasure ℝ,
      Integrable id (M:Measure ℝ) ∧
      (∫ x : ℝ,x ∂(M:Measure ℝ))=β ∧
      Integrable (fun x : ℝ=>x^2) (M:Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(M:Measure ℝ))=2-Real.pi^2/6+β^2 ∧
      (prattGEMMarkedProduct (M:Measure ℝ)).map prattGEMValue=(M:Measure ℝ) ∧
      Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 M) ∧
      Tendsto (fun u=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
        (M:Measure ℝ)) atTop (𝓝 0) := by
  obtain ⟨μ,hμ,I,hMean,hSq,hVar,hFix⟩ := pratt_gem_actual_model_full_moments β
  let M : ProbabilityMeasure ℝ := ⟨μ,hμ⟩
  refine ⟨M,I,hMean,hSq,hVar,hFix,?_⟩
  exact pratt_actual_depth_convergence_from_cluster_half_contraction H c hTc hc β hβ
    M hMean hSq hVar (pratt_label_actual_prime_cluster_half_contraction H c hTc hc M I hFix)

theorem pratt_labels_actual_mean_depth_original_limit_from_H (H : PrattLabelsExternalH) :
    ∃ β : ℝ, ∃ M : ProbabilityMeasure ℝ,
      Integrable id (M:Measure ℝ) ∧
      (∫ x : ℝ,x ∂(M:Measure ℝ))=β ∧
      Integrable (fun x : ℝ=>x^2) (M:Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(M:Measure ℝ))=2-Real.pi^2/6+β^2 ∧
      (prattGEMMarkedProduct (M:Measure ℝ)).map prattGEMValue=(M:Measure ℝ) ∧
      Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 M) ∧
      Tendsto (fun u=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
        (M:Measure ℝ)) atTop (𝓝 0) := by
  obtain ⟨β,hβ₀⟩ := pratt_labels_depth_root_mean_limit H
  have hβ : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β) :=
    hβ₀.comp Real.tendsto_exp_atTop
  obtain ⟨c,hC,hP,hSum,hPos,hTc,hScalar,hL1⟩ := pratt_labels_principal_source H
  have hc : 0 < ∑' q,c q := (hPos 2 Nat.prime_two).trans_le (hSum.le_tsum 2 (fun q _=>hC q))
  exact ⟨β,pratt_labels_actual_mean_depth_original_limit H c hTc hc β hβ⟩

#print axioms pratt_label_actual_prime_cluster_half_contraction
#print axioms pratt_labels_actual_mean_depth_original_limit_from_H
end
end Pratt
