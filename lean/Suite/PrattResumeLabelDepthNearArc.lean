import Suite.PrattResumeLabelDepthIntegratingFactor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem pratt_label_depth_factor_norm (z : ℂ) (u : ℝ) (hu : 0<u) :
    ‖prattLabelDepthFactor z u‖=u^z.re := by
  unfold prattLabelDepthFactor
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Real.rpow_def_of_pos hu,mul_comm]

def prattLabelDepthLeadingCoefficient (z : ℂ) (F : ℕ→ℂ) : ℂ :=
  prattLabelDepthFactor (-z) 4*prattLabelDepthPrimitive F 4+
    ∫ t in Ioi (4:ℝ), prattLabelDepthFactor (-z) t*prattLabelDepthError z F t

theorem pratt_label_depth_near_arc_primitive (a B K : ℝ) (ha : 0<a) (hB : 0<B) (hK : 0<K)
    (F : ℕ→ℂ) (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) (z : ℂ)
    (hb : 1<a+z.re)
    (hE : ∀ u : ℝ,4≤u→‖prattLabelDepthError z F u‖≤K*u^(-a))
    (u : ℝ) (hu : 4≤u) :
    ‖prattLabelDepthPrimitive F u-prattLabelDepthLeadingCoefficient z F*
      prattLabelDepthFactor z u‖≤(K/(a+z.re-1))*u^(1-a) := by
  let e : ℝ := -(a+z.re)
  let W := prattLabelDepthFactor (-z)
  let V (t : ℝ) := W t*prattLabelDepthError z F t
  have hEn : e < -1 := by unfold e; linarith
  have hu₀ : 0<u := by linarith
  have hP t (ht : 4≤t) : ‖V t‖≤K*t^e := by
    have ht₀ : 0<t := by linarith
    unfold V W
    rw [norm_mul,pratt_label_depth_factor_norm _ t ht₀,Complex.neg_re]
    refine (mul_le_mul_of_nonneg_left (hE t ht) (by positivity)).trans_eq ?_
    calc
      _ = K*(t^(-z.re)*t^(-a)) := by ring
      _ = _ := by rw [←Real.rpow_add ht₀,show -z.re+-a=e by unfold e; ring]
  have hMeas : Measurable V := by
    have hA : Measurable (prattLabelDepthPrimitive F) :=
      (pratt_label_depth_primitive_continuous F B hB hF).measurable
    have hW : Measurable W := Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
    exact hW.mul ((pratt_label_depth_mean_measurable F).sub
      ((measurable_const.mul hA).div Complex.continuous_ofReal.measurable))
  have hIntegrable (v : ℝ) (hv : 4≤v) : IntegrableOn V (Ioi v) := by
    have hL : 0<v := by linarith
    refine ((integrableOn_Ioi_rpow_of_lt hEn hL).const_mul K).mono'
      hMeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun t ht=>hP t (hv.trans ht.le))
  have hTail :
      ‖∫ t in Ioi u,V t‖≤(K/(a+z.re-1))*u^(1-a-z.re) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hInt := hIntegrable u hu
    have hJ := (integrableOn_Ioi_rpow_of_lt hEn hu₀).const_mul K
    have hL : ∀ᵐ t ∂volume.restrict (Ioi u),‖V t‖≤K*t^e := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun t ht=>hP t (hu.trans ht.le))
    refine (integral_mono_ae hInt.norm hJ hL).trans_eq ?_
    rw [integral_const_mul,integral_Ioi_rpow_of_lt hEn hu₀]
    have hE' : e+1=1-a-z.re := by unfold e; ring
    rw [hE']
    have hh : a+z.re-1≠0 := by linarith
    field_simp [hh,show 1-a-z.re≠0 by linarith]
    ring
  have hInterval :
      (∫ t in Ioi (4:ℝ),V t)=(∫ t in (4:ℝ)..u,V t)+(∫ t in Ioi u,V t) := by
    have HE : Ioi (4:ℝ)=Ioc 4 u∪Ioi u := by
      ext t
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro ht
        by_cases h : t≤u
        · exact Or.inl ⟨ht,h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨ht,_⟩|ht)
        · exact ht
        · linarith
    rw [intervalIntegral.integral_of_le hu,HE]
    exact MeasureTheory.setIntegral_union (f:=V) (s:=Ioc (4:ℝ) u) (t:=Ioi u)
      (disjoint_left.mpr (fun t ht htu=>not_lt_of_ge ht.2 htu))
      measurableSet_Ioi ((hIntegrable 4 le_rfl).mono_set (fun t ht=>ht.1)) (hIntegrable u hu)
  let A := prattLabelDepthPrimitive F
  have hBase := pratt_label_depth_integrating_factor_formula F B hB hF z 4 (by norm_num)
  have hNow := pratt_label_depth_integrating_factor_formula F B hB hF z u (by linarith)
  have hi : W 4*prattLabelDepthFactor z 4=1 := by
    unfold W prattLabelDepthFactor
    rw [←Complex.exp_add,show (-z)*(Real.log (4:ℝ):ℂ)+z*(Real.log (4:ℝ):ℂ)=0 by ring,Complex.exp_zero]
  have hInt1 (t : ℝ) (ht : 1≤t) : IntervalIntegrable V volume 1 t := by
    have hW : ContinuousOn W (Icc 1 t) := by
      intro v hv
      exact (pratt_label_depth_factor_derivative (-z) v (by linarith [hv.1])).continuousAt.continuousWithinAt
    have hC : ContinuousOn (fun v=>z*A v/(v:ℂ)) (Icc 1 t) :=
      (continuousOn_const.mul (pratt_label_depth_primitive_continuous F B hB hF).continuousOn).div
        Complex.continuous_ofReal.continuousOn (fun v hv=>Complex.ofReal_ne_zero.mpr (by linarith [hv.1]))
    have hR := pratt_label_depth_mean_interval_integrable_all F B hB hF 1 t
    have hE' : IntervalIntegrable (prattLabelDepthError z F) volume 1 t :=
      hR.sub (hC.intervalIntegrable_of_Icc ht)
    exact hE'.continuousOn_mul (by simpa only [uIcc_of_le ht] using hW)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt1 4 (by norm_num))
    (show IntervalIntegrable V volume 4 u from intervalIntegrable_iff_integrableOn_Ioc_of_le hu |>.mpr
      ((hIntegrable 4 le_rfl).mono_set (fun v hv=>hv.1)))
  change A 4=prattLabelDepthFactor z 4*(A 1+(∫ t in (1:ℝ)..4,V t)) at hBase
  change A u=prattLabelDepthFactor z u*(A 1+(∫ t in (1:ℝ)..u,V t)) at hNow
  have hExact : A u-prattLabelDepthLeadingCoefficient z F*prattLabelDepthFactor z u =
      -(∫ t in Ioi u,V t)*prattLabelDepthFactor z u := by
    unfold prattLabelDepthLeadingCoefficient
    change A u-(W 4*A 4+(∫ t in Ioi (4:ℝ),V t))*prattLabelDepthFactor z u=_
    rw [hNow,hBase,←mul_assoc (W 4),hi,one_mul,hInterval,←hAdd]
    ring
  rw [hExact,norm_mul,norm_neg,pratt_label_depth_factor_norm _ u hu₀]
  refine (mul_le_mul_of_nonneg_right hTail (by positivity)).trans_eq ?_
  calc
    _ = (K/(a+z.re-1))*(u^(1-a-z.re)*u^z.re) := by ring
    _ = _ := by rw [←Real.rpow_add hu₀,show 1-a-z.re+z.re=1-a by ring]

#print axioms pratt_label_depth_factor_norm
#print axioms pratt_label_depth_near_arc_primitive
end
end Pratt
