import Suite.PrattResumeLabelDepthPrimitive
import Suite.PrattResumeLabelRenewalMeanCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_depth_mean_measurable (F : ℕ→ℂ) :
    Measurable (prattLabelDepthMean F) := by
  have HM : Measurable (fun t : ℝ=>⌊Real.exp t⌋₊) := by
    refine measurable_to_countable' (fun (n:ℕ)=>?_)
    have HH : (fun t : ℝ=>⌊Real.exp t⌋₊) ⁻¹' ({n}:Set ℕ)=Real.exp ⁻¹' Ico (n:ℝ) ((n:ℝ)+1) := by
      ext t
      exact Nat.floor_eq_iff (Real.exp_pos _).le
    rw [HH]
    exact Real.continuous_exp.measurable measurableSet_Ico
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).measurable.mul
    ((measurable_of_countable (fun n : ℕ=>∑ p∈(Finset.Icc 1 n).filter Nat.Prime,F p)).comp HM)

theorem pratt_label_depth_mean_right_continuity (F : ℕ→ℂ) (u : ℝ) :
    ContinuousWithinAt (prattLabelDepthMean F) (Ici u) u := by
  let N := ⌊Real.exp u⌋₊
  let f : ℝ→ℂ := fun t=>(Real.exp (-t):ℂ)*(∑ p∈(Finset.Icc 1 N).filter Nat.Prime,F p)
  have hR : Real.exp u<(N:ℝ)+1 := Nat.lt_floor_add_one _
  have hH := Real.continuous_exp.continuousAt.eventually (eventually_lt_nhds hR)
  have hc : ContinuousWithinAt f (Ici u) u :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul
      continuous_const).continuousWithinAt
  apply hc.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
  filter_upwards [hH.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htu
  have hs : (N:ℝ)≤Real.exp t := (Nat.floor_le (Real.exp_pos u).le).trans
    (Real.exp_le_exp.mpr htu)
  have he : ⌊Real.exp t⌋₊=N := (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨hs,ht⟩
  simp [prattLabelDepthMean,prattLabelExpPrimeCut,f,he]

theorem pratt_label_depth_mean_coordinates (F : ℕ→ℂ) (u : ℝ) :
    (prattLabelDepthMean F u).re=prattLabelRenewalProfile (fun p=>(F p).re) u ∧
    (prattLabelDepthMean F u).im=prattLabelRenewalProfile (fun p=>(F p).im) u := by
  constructor <;> simp only [prattLabelDepthMean,prattLabelExpPrimeCut,prattLabelRenewalProfile,
    prattLabelExpPrimeSum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_sum,Complex.im_sum,zero_mul,sub_zero,add_zero]

theorem pratt_label_depth_mean_interval_integrable (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ))
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    IntervalIntegrable (prattLabelDepthMean F) volume a b := by
  apply IntegrableOn.intervalIntegrable
  have HB : IntegrableOn (fun _ : ℝ=>(8*B*Real.log 2:ℝ)) (uIcc a b) volume :=
    integrableOn_const.mpr (Or.inr (isCompact_uIcc (a:=a) (b:=b)).measure_lt_top)
  refine Integrable.mono' HB (pratt_label_depth_mean_measurable F).aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_uIcc)]
  apply Eventually.of_forall
  intro t ht
  have ht₀ : 0≤t := (le_min ha hb).trans ht.1
  have he := pratt_label_depth_mean_coordinates F t
  have hR (q : ℕ) (hq : q.Prime) : |(F q).re|≤B*Real.log (q:ℝ) :=
    (Complex.abs_re_le_norm _).trans (hF q hq)
  have hI (q : ℕ) (hq : q.Prime) : |(F q).im|≤B*Real.log (q:ℝ) :=
    (Complex.abs_im_le_norm _).trans (hF q hq)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [he.1,he.2]
  exact (add_le_add (pratt_label_renewal_arbitrary_profile _ B hB hR t ht₀)
    (pratt_label_renewal_arbitrary_profile _ B hB hI t ht₀)).trans_eq (by ring)

theorem pratt_label_depth_primitive_exact (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ))
    (u : ℝ) (hu : 0≤u) :
    prattLabelDepthPrimitive F u=∫ t in (0:ℝ)..u,prattLabelDepthMean F t := by
  have hInt := pratt_label_depth_mean_interval_integrable F B hB hF 0 u le_rfl hu
  apply Complex.ext
  · change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).re) t)=
      Complex.reCLM (∫ t in (0:ℝ)..u,prattLabelDepthMean F t)
    rw [←Complex.reCLM.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (pratt_label_depth_mean_coordinates F t).1.symm
  · change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).im) t)=
      Complex.imCLM (∫ t in (0:ℝ)..u,prattLabelDepthMean F t)
    rw [←Complex.imCLM.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (pratt_label_depth_mean_coordinates F t).2.symm

theorem pratt_label_depth_primitive_right_derivative (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ))
    (u : ℝ) (hu : 0≤u) :
    HasDerivWithinAt (prattLabelDepthPrimitive F) (prattLabelDepthMean F u) (Ioi u) u := by
  have hInt := pratt_label_depth_mean_interval_integrable F B hB hF 0 u le_rfl hu
  have hc : ContinuousWithinAt (prattLabelDepthMean F) (Ioi u) u :=
    (pratt_label_depth_mean_right_continuity F u).mono Ioi_subset_Ici_self
  have hm : StronglyMeasurableAtFilter (prattLabelDepthMean F) (𝓝[Ioi u] u) volume :=
    (pratt_label_depth_mean_measurable F).stronglyMeasurable.stronglyMeasurableAtFilter
  have H := (intervalIntegral.integral_hasDerivWithinAt_right (s:=Ici u) hInt hm hc).mono Ioi_subset_Ici_self
  exact H.congr (fun t ht=>(pratt_label_depth_primitive_exact F B hB hF t (hu.trans (le_of_lt ht)))) 
    (pratt_label_depth_primitive_exact F B hB hF u hu)

theorem pratt_label_depth_mean_zero_nonpos (F : ℕ→ℂ) (u : ℝ) (hu : u≤0) :
    prattLabelDepthMean F u=0 := by
  have hN : ⌊Real.exp u⌋₊≤1 := by
    simpa only [Nat.floor_one] using Nat.floor_mono (Real.exp_le_one_iff.mpr hu)
  have hE : prattLabelExpPrimeCut u=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p,hp⟩
    obtain ⟨hp,hP⟩:=Finset.mem_filter.mp hp
    have hh := (Finset.mem_Icc.mp hp).2
    have h₂ := hP.two_le
    omega
  simp [prattLabelDepthMean,hE]

theorem pratt_label_depth_mean_interval_integrable_all (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) (a b : ℝ) :
    IntervalIntegrable (prattLabelDepthMean F) volume a b := by
  apply IntegrableOn.intervalIntegrable
  have HB : IntegrableOn (fun _ : ℝ=>(8*B*Real.log 2:ℝ)) (uIcc a b) volume :=
    integrableOn_const.mpr (Or.inr (isCompact_uIcc (a:=a) (b:=b)).measure_lt_top)
  refine Integrable.mono' HB (pratt_label_depth_mean_measurable F).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro t
  by_cases ht : 0≤t
  · have he := pratt_label_depth_mean_coordinates F t
    have hR (q : ℕ) (hq : q.Prime) : |(F q).re|≤B*Real.log (q:ℝ) :=
      (Complex.abs_re_le_norm _).trans (hF q hq)
    have hI (q : ℕ) (hq : q.Prime) : |(F q).im|≤B*Real.log (q:ℝ) :=
      (Complex.abs_im_le_norm _).trans (hF q hq)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [he.1,he.2]
    exact (add_le_add (pratt_label_renewal_arbitrary_profile _ B hB hR t ht)
      (pratt_label_renewal_arbitrary_profile _ B hB hI t ht)).trans_eq (by ring)
  · rw [pratt_label_depth_mean_zero_nonpos F t (le_of_not_ge ht),norm_zero]
    positivity

theorem pratt_label_depth_primitive_continuous (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) :
    Continuous (prattLabelDepthPrimitive F) := by
  have hc := intervalIntegral.continuous_primitive
    (pratt_label_depth_mean_interval_integrable_all F B hB hF) 0
  have he (u : ℝ) : prattLabelDepthPrimitive F u=∫ t in (0:ℝ)..u,prattLabelDepthMean F t := by
    by_cases hu : 0≤u
    · exact pratt_label_depth_primitive_exact F B hB hF u hu
    · have hInt := pratt_label_depth_mean_interval_integrable_all F B hB hF 0 u
      apply Complex.ext
      · change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).re) t)=
          Complex.reCLM (∫ t in (0:ℝ)..u,prattLabelDepthMean F t)
        rw [←Complex.reCLM.intervalIntegral_comp_comm hInt]
        apply intervalIntegral.integral_congr
        intro t ht
        exact (pratt_label_depth_mean_coordinates F t).1.symm
      · change (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).im) t)=
          Complex.imCLM (∫ t in (0:ℝ)..u,prattLabelDepthMean F t)
        rw [←Complex.imCLM.intervalIntegral_comp_comm hInt]
        apply intervalIntegral.integral_congr
        intro t ht
        exact (pratt_label_depth_mean_coordinates F t).2.symm
  rw [show prattLabelDepthPrimitive F=(fun u=>∫ t in (0:ℝ)..u,prattLabelDepthMean F t) from funext he]
  exact hc

#print axioms pratt_label_depth_primitive_continuous
#print axioms pratt_label_depth_mean_right_continuity
#print axioms pratt_label_depth_primitive_right_derivative
end
end Pratt
