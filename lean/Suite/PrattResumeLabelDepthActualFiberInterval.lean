import Suite.PrattResumeLabelDepthMarkedWindowWeakLimit
import Suite.PrattResumeLabelDepthMarkedWindowLawBound
import Suite.PrattResumeLabelDepthMarkedDisintegration
import Suite.PrattResumeLabelDepthActualRootMarkLaw
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelSubtractTest (F : PrattBoundedSmoothTest) (c : ℝ) : PrattBoundedSmoothTest :=
  ⟨fun x=>F.f x-c,F.d,(fun x=>(F.deriv x).sub_const c),
    by obtain ⟨C,hC⟩:=F.bound
       exact ⟨C+|c|,fun x=>(abs_sub _ _).trans (add_le_add_right (hC x) _)⟩,F.lip⟩

theorem pratt_label_actual_marked_interval_test_limit
    (H : PrattLabelsExternalH) (B : ℕ→ℝ) (K : ℝ) (hK : 0≤K)
    (hQ : ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K)
    (u : ℕ→ℝ) (hu : Tendsto u atTop atTop) (ν : ProbabilityMeasure PrattMarkedSpace)
    (hν : Tendsto (prattLabelNormalizedMarkedLaw B∘u) atTop (𝓝 ν))
    (M : ProbabilityMeasure ℝ) (D : ℝ) (hD : 0≤D)
    (hL : ∀ η∈PrattRootMarkLimitSet B,PrattSmoothLawBound η M D)
    (F : PrattBoundedSmoothTest) (s t : ℝ) (hs : 0<s) (hst : s<t) (ht : t<1) :
    |(∫ z in Ioc s t×ˢ univ,F.f z.2 ∂prattLabelMarkedRealExtension ν)-
        (t-s)*(∫ z,F.f z ∂(M:Measure ℝ))|≤D*(t-s) := by
  let J := ∫ z,F.f z ∂(M:Measure ℝ)
  let G := prattLabelSubtractTest F J
  let S := prattMarkIoc s t
  let μ := prattLabelNormalizedMarkedLaw B∘u
  have hM (a : ℝ) (ha : 0≤a) (ha' : a≤1) :
      Tendsto (fun n=>(μ n:Measure PrattMarkedSpace).real (prattMarkIic a)) atTop (𝓝 a) :=
    (pratt_label_marked_normalized_cdf_tendsto B a ha ha').comp hu
  have hνM (a : ℝ) (ha : 0≤a) (ha' : a≤1) :
      (ν : Measure PrattMarkedSpace).real (prattMarkIic a)=a := by
    unfold prattMarkIic
    rw [Measure.real_def,pratt_label_marked_limit_first_marginal_cdf B u hu ν hν a ha ha',
      ENNReal.toReal_ofReal ha]
  have hMeas :
      Tendsto (fun n=>(μ n:Measure PrattMarkedSpace).real S) atTop (𝓝 (t-s)) := by
    simp only [S,pratt_label_marked_window_measure _ s t hst.le]
    exact (hM t (hs.le.trans hst.le) ht.le).sub (hM s hs.le (hst.trans ht).le)
  have hNu : (ν:Measure PrattMarkedSpace).real S=t-s := by
    rw [show S=prattMarkIoc s t from rfl,pratt_label_marked_window_measure ν s t hst.le,
      hνM t (hs.le.trans hst.le) ht.le,hνM s hs.le (hst.trans ht).le]
  have hTest :=
    pratt_label_marked_window_weak_test μ ν hν hM hνM G s t hs.le hst ht
  have h8 : Tendsto (fun n : ℕ=>8/prattLabelMarkedTotal (u n)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n : ℕ=>(prattLabelMarkedTotal (u n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (pratt_label_marked_total_atTop.comp hu)
    simpa only [div_eq_mul_inv,mul_zero] using ht0.const_mul 8
  have hB (ε : ℝ) (hε : 0<ε) :
      |∫ z in S,G.f z.2 ∂(ν:Measure PrattMarkedSpace)|≤(D+ε)*(t-s) := by
    have hU := pratt_actual_root_mark_limit_universal_test H B K hK hQ (prattSmoothBundled G)
      (-D) D (fun η hη=>by
        simp only [pratt_smooth_bundled_apply]
        have h := hL η hη F
        change |(∫ x,F.f x ∂(η:Measure ℝ))-J|≤D at h
        have hG := abs_le.mp h
        change -D≤(∫ x,F.f x-J ∂(η:Measure ℝ)) ∧ (∫ x,F.f x-J ∂(η:Measure ℝ))≤D
        rw [integral_sub (pratt_smooth_test_integrable η F) (integrable_const _),integral_const]
        simpa [Measure.real] using hG) ε hε
    have hActual : ∀ᶠ v : ℝ in atTop,
        |(∑ q∈prattLabelExpPrimeCut v,G.f (B q))/((prattLabelExpPrimeCut v).card:ℝ)|≤D+ε := by
      filter_upwards [hU,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)]
        with v hv hP hv'
      have hp : (0:ℝ)<(prattLabelExpPrimeCut v).card :=
        (div_pos (Real.exp_pos v) (mul_pos (by norm_num : (0:ℝ)<6) (zero_lt_one.trans_le hv'))).trans_le hP
      have hNon : (prattLabelExpPrimeCut v).Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
      rw [pratt_actual_root_mark_law_integral B v hNon] at hv
      simp_rw [pratt_smooth_bundled_apply] at hv
      exact abs_le.mpr ⟨by linarith only [hv.1],hv.2.le⟩
    have hLam := pratt_label_marked_interval_normalized_bound H B G.f s t (D+ε) hs hst ht.le
      (by positivity) hActual
    have hTerm := (hMeas.add h8).const_mul (D+ε)
    rw [add_zero] at hTerm
    exact le_of_tendsto_of_tendsto hTest.abs hTerm (hu.eventually hLam)
  have hB' : |∫ z in S,G.f z.2 ∂(ν:Measure PrattMarkedSpace)|≤D*(t-s) := by
    apply le_of_not_gt
    intro h
    let ε := (|∫ z in S,G.f z.2 ∂(ν:Measure PrattMarkedSpace)|-D*(t-s))/(2*(t-s))
    have hε : 0<ε := div_pos (sub_pos.mpr h) (by linarith)
    have hE := hB ε hε
    have hEq : (D+ε)*(t-s)=
        (|∫ z in S,G.f z.2 ∂(ν:Measure PrattMarkedSpace)|+D*(t-s))/2 := by
      unfold ε
      field_simp [(sub_pos.mpr hst).ne'] <;> ring
    rw [hEq] at hE
    linarith
  have hI : Measurable (fun z : PrattMarkedSpace=>(z.1.val,z.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hf : AEStronglyMeasurable (fun z : ℝ×ℝ=>F.f z.2) (prattLabelMarkedRealExtension ν) :=
    (F.cont.measurable.comp measurable_snd).aestronglyMeasurable
  have he : (∫ z in Ioc s t×ˢ univ,F.f z.2 ∂prattLabelMarkedRealExtension ν)=
      ∫ z in S,F.f z.2 ∂(ν:Measure PrattMarkedSpace) := by
    rw [prattLabelMarkedRealExtension,setIntegral_map (measurableSet_Ioc.prod MeasurableSet.univ)
      hf hI.aemeasurable]
    rw [show (fun z : PrattMarkedSpace=>(z.1.val,z.2)) ⁻¹' (Ioc s t×ˢ univ)=S by
      ext z; simp [S,prattMarkIoc]]
  rw [he]
  change |(∫ z in S,F.f z.2 ∂(ν:Measure PrattMarkedSpace))-(t-s)*J|≤_
  have hi : Integrable (fun z : PrattMarkedSpace=>F.f z.2) (ν:Measure PrattMarkedSpace) := by
    obtain ⟨C,hC⟩:=F.bound
    exact (integrable_const C).mono' (F.cont.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun z=>by simpa only [Real.norm_eq_abs] using hC z.2))
  have hLast := hB'
  change |∫ z in S,F.f z.2-J ∂(ν:Measure PrattMarkedSpace)|≤D*(t-s) at hLast
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,hNu,smul_eq_mul] at hLast
  exact hLast

#print axioms pratt_label_actual_marked_interval_test_limit
end
end Pratt
