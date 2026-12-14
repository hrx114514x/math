import Suite.PrattResumeLabelDepthNearArc
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2600000

theorem pratt_label_depth_far_arc_primitive (a B K J r : ℝ) (ha : 0<a) (hB : 0<B) (hK : 0<K)
    (hJ : 0≤J) (hr : 0≤r) (har : 1<a+r)
    (F : ℕ→ℂ) (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) (z : ℂ) (hb : z.re≤r)
    (hFour : ‖prattLabelDepthPrimitive F 4‖≤J)
    (hE : ∀ u : ℝ,4≤u→‖prattLabelDepthError z F u‖≤K*u^(-a))
    (u : ℝ) (hu : 4≤u) :
    ‖prattLabelDepthPrimitive F u‖≤
      (J+K*(4:ℝ)^(1-a-r)/(a+r-1))*u^r := by
  let A := prattLabelDepthPrimitive F
  let W := prattLabelDepthFactor (-z)
  let V (t : ℝ) := W t*prattLabelDepthError z F t
  let Q := prattLabelDepthFactor z u
  let e := -(a+r)
  have hu₀ : 0<u := by linarith
  have hInt (t : ℝ) (ht : 1≤t) : IntervalIntegrable V volume 1 t := by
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
  have hI₄ : IntervalIntegrable V volume 4 u :=
    (hInt u (by linarith)).mono_set (by
      rw [uIcc_of_le hu,uIcc_of_le (by linarith : 1≤u)]
      exact Icc_subset_Icc_left (by norm_num))
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt 4 (by norm_num)) hI₄
  have hBase := pratt_label_depth_integrating_factor_formula F B hB hF z 4 (by norm_num)
  have hNow := pratt_label_depth_integrating_factor_formula F B hB hF z u (by linarith)
  have hi : W 4*prattLabelDepthFactor z 4=1 := by
    unfold W prattLabelDepthFactor
    rw [←Complex.exp_add,show (-z)*(Real.log (4:ℝ):ℂ)+z*(Real.log (4:ℝ):ℂ)=0 by ring,Complex.exp_zero]
  change A 4=prattLabelDepthFactor z 4*(A 1+(∫ t in (1:ℝ)..4,V t)) at hBase
  change A u=Q*(A 1+(∫ t in (1:ℝ)..u,V t)) at hNow
  have he : A u=Q*W 4*A 4+∫ t in (4:ℝ)..u,Q*V t := by
    rw [hNow,hBase,mul_assoc Q,←mul_assoc (W 4),hi,one_mul,←hAdd,
      intervalIntegral.integral_const_mul]
    ring
  have hR (t : ℝ) (ht₀ : 0<t) (ht : t≤u) :
      ‖Q‖*‖W t‖≤u^r*t^(-r) := by
    unfold Q W
    rw [pratt_label_depth_factor_norm z u hu₀,pratt_label_depth_factor_norm (-z) t ht₀,
      Complex.neg_re,Real.rpow_neg ht₀.le,Real.rpow_neg ht₀.le,←div_eq_mul_inv,←div_eq_mul_inv,
      ←Real.div_rpow hu₀.le ht₀.le,←Real.div_rpow hu₀.le ht₀.le]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div₀ ht₀).mpr ht) hb
  have hMain : ‖Q*W 4*A 4‖≤J*u^r := by
    rw [norm_mul,norm_mul]
    refine (mul_le_mul (hR 4 (by norm_num) hu) hFour (norm_nonneg _) (by positivity)).trans ?_
    have h₄ : (4:ℝ)^(-r)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4)
        (show -r≤0 by linarith)
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h₄) hJ).trans_eq (mul_comm _ _)
  have hLocal (t : ℝ) (ht : t∈Icc 4 u) : ‖Q*V t‖≤ (K*u^r)*t^e := by
    have ht₀ : 0<t := by linarith [ht.1]
    unfold V
    rw [←mul_assoc,norm_mul,norm_mul]
    refine (mul_le_mul (hR t ht₀ ht.2) (hE t ht.1) (norm_nonneg _) (by positivity)).trans_eq ?_
    calc
      _ = (K*u^r)*(t^(-r)*t^(-a)) := by ring
      _ = _ := by rw [←Real.rpow_add ht₀,show -r+-a=e by unfold e; ring]
  have hIe : e < -1 := by unfold e; linarith
  have hJ₀ : IntegrableOn (fun t : ℝ=>(K*u^r)*t^e) (Ioi (4:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hIe (by norm_num : (0:ℝ)<4)).const_mul (K*u^r)
  have hJ₁ : IntegrableOn (fun t : ℝ=>(K*u^r)*t^e) (Ioc 4 u) := hJ₀.mono_set (fun t ht=>ht.1)
  have hh₁ : IntegrableOn (fun t=>‖Q*V t‖) (Ioc 4 u) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (hI₄.const_mul Q)).norm
  have hTail :
      ‖∫ t in (4:ℝ)..u,Q*V t‖≤(K*(4:ℝ)^(1-a-r)/(a+r-1))*u^r := by
    rw [intervalIntegral.integral_of_le hu]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hLe₀ : ∀ᵐ t ∂volume.restrict (Ioc 4 u),‖Q*V t‖≤(K*u^r)*t^e := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall (fun t ht=>hLocal t ⟨ht.1.le,ht.2⟩)
    refine (integral_mono_ae hh₁ hJ₁ hLe₀).trans ((setIntegral_mono_set hJ₀ ?_ ?_).trans_eq ?_)
    · change ∀ᵐ t ∂volume.restrict (Ioi (4:ℝ)),0≤(K*u^r)*t^e
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun t ht=>mul_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [show (4:ℝ)<t from ht]) _))
    · exact Eventually.of_forall (fun t ht=>ht.1)
    · rw [integral_const_mul,integral_Ioi_rpow_of_lt hIe (by norm_num : (0:ℝ)<4)]
      rw [show e+1=1-a-r by unfold e; ring]
      field_simp [show a+r-1≠0 by linarith,show 1-a-r≠0 by linarith]
      ring
  change ‖A u‖≤_
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hMain hTail).trans_eq (by ring))

#print axioms pratt_label_depth_far_arc_primitive
end
end Pratt
