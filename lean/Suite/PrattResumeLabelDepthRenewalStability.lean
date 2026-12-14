import Suite.PrattResumeLabelDepthFarArc
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_depth_renewal_stability
    (A E : ℝ→ℂ) (z : ℂ) (hZ : z.re≤1)
    (s R K : ℝ) (hs : 0<s) (hR : 1≤R) (hK : 0≤K)
    (hInt : ∀ u≥R,IntervalIntegrable (fun t=>prattLabelDepthFactor (-z) t*E t) volume R u)
    (hEq : ∀ u≥R,A u=prattLabelDepthFactor z u*
      (prattLabelDepthFactor (-z) R*A R+
        ∫ t in R..u,prattLabelDepthFactor (-z) t*E t))
    (hE : ∀ u≥R,‖E u‖≤K*u^s)
    (u : ℝ) (hu : R≤u) :
    ‖A u‖≤(‖A R‖+K/s)*u^(s+1) := by
  have hR₀ : 0<R := by linarith
  have hU₀ : 0<u := hR₀.trans_le hu
  let Q := prattLabelDepthFactor z u
  let W := prattLabelDepthFactor (-z)
  let V (t : ℝ) := Q*(W t*E t)
  have hQW (t : ℝ) (ht : t∈Icc R u) : ‖Q‖*‖W t‖≤u/t := by
    have ht₀ := hR₀.trans_le ht.1
    unfold Q W
    rw [pratt_label_depth_factor_norm z u hU₀,pratt_label_depth_factor_norm (-z) t ht₀,
      Complex.neg_re,Real.rpow_neg ht₀.le,←div_eq_mul_inv,←Real.div_rpow hU₀.le ht₀.le]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ((one_le_div₀ ht₀).mpr ht.2) hZ
  have hV (t : ℝ) (ht : t∈Icc R u) : ‖V t‖≤(K*u)*t^(s-1) := by
    have ht₀ := hR₀.trans_le ht.1
    unfold V
    rw [←mul_assoc,norm_mul,norm_mul]
    refine (mul_le_mul (hQW t ht) (hE t ht.1) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub ht₀,Real.rpow_one]
    ring
  have hMain : ‖Q*(W R*A R)‖≤‖A R‖*u^(s+1) := by
    rw [←mul_assoc,norm_mul,norm_mul]
    have h₀ := hQW R ⟨le_rfl,hu⟩
    have h₁ : u/R≤u := div_le_self hU₀.le hR
    have h₂ : u≤u^(s+1) := by
      nth_rw 1 [←Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le (hR.trans hu) (by linarith)
    exact (mul_le_mul_of_nonneg_right (h₀.trans (h₁.trans h₂)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hComp : IntervalIntegrable (fun t : ℝ=>(K*u)*t^(s-1)) volume R u := by
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<s-1)).const_mul (K*u)
  have hA : ‖∫ t in R..u,V t‖≤(K/s)*u^(s+1) := by
    have hAe : ∀ᵐ t ∂volume.restrict (uIoc R u),‖V t‖≤(K*u)*t^(s-1) := by
      rw [uIoc_of_le hu,ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall (fun t ht=>hV t ⟨ht.1.le,ht.2⟩)
    refine (intervalIntegral.norm_integral_le_of_norm_le hAe hComp).trans ?_
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu (fun t ht=>mul_nonneg (mul_nonneg hK hU₀.le) (Real.rpow_nonneg (hR₀.trans_le ht.1).le _)))]
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),sub_add_cancel]
    have hNon : 0≤R^s := Real.rpow_nonneg hR₀.le _
    calc
      (K*u)*((u^s-R^s)/s)≤(K*u)*(u^s/s) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ hNon) hs.le)
          (mul_nonneg hK hU₀.le)
      _=(K/s)*u^(s+1) := by rw [Real.rpow_add hU₀,Real.rpow_one]; ring
  rw [hEq u hu,mul_add,←intervalIntegral.integral_const_mul]
  exact (norm_add_le _ _).trans ((add_le_add hMain hA).trans_eq (by ring))

#print axioms pratt_label_depth_renewal_stability
end
end Pratt
