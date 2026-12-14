import Suite.PrattResumeLabelDepthUnrestrictedCalculus
import Suite.PrattResumeLabelDepthResidualFactor
import Suite.PrattResumeLabelDepthRenewalStability
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1200000

theorem pratt_label_depth_actual_renewal_stability (F : ℕ→ℂ) (z : ℂ) (hz : ‖z‖≤1)
    (s R K : ℝ) (hs : 0<s) (hR : 1≤R) (hK : 0≤K)
    (hE : ∀ u≥R, ‖prattLabelDepthError z F u‖≤K*u^s) :
    ∀ u≥R,‖prattLabelDepthMean F u‖≤(‖prattLabelDepthPrimitive F R‖+K/s+K+1)*u^s := by
  let A := prattLabelDepthPrimitive F
  let E := prattLabelDepthError z F
  let W := prattLabelDepthFactor (-z)
  have hR₀ : 0<R := by linarith
  have hZ : z.re≤1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz)
  have hCont (u : ℝ) (hu : R≤u) : ContinuousOn A (Icc R u) := by
    have hU := hR₀.trans_le hu
    have h0 : 0≤u := hU.le
    have H := pratt_label_depth_mean_interval_integrable_unrestricted F 0 u le_rfl h0
    have HI := (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mp H
    rw [←uIcc_of_le h0] at HI
    have hc := intervalIntegral.continuousOn_primitive_interval HI
    rw [uIcc_of_le h0] at hc
    exact (hc.mono (Icc_subset_Icc_left hR₀.le)).congr
      (fun t ht=>pratt_label_depth_primitive_exact_unrestricted F t (hR₀.le.trans ht.1))
  have hInt (u : ℝ) (hu : R≤u) : IntervalIntegrable (fun t=>W t*E t) volume R u := by
    have hTerm : ContinuousOn (fun t=>z*A t/(t:ℂ)) (Icc R u) :=
      (continuousOn_const.mul (hCont u hu)).div Complex.continuous_ofReal.continuousOn
        (fun t ht=>Complex.ofReal_ne_zero.mpr (hR₀.trans_le ht.1).ne')
    have H : IntervalIntegrable E volume R u :=
      (pratt_label_depth_mean_interval_integrable_unrestricted F R u hR₀.le
        (hR₀.le.trans hu)).sub (hTerm.intervalIntegrable_of_Icc hu)
    have hW : ContinuousOn W (Icc R u) := by
      intro t ht
      exact (pratt_label_depth_factor_derivative (-z) t (hR₀.trans_le ht.1)).continuousAt.continuousWithinAt
    exact H.continuousOn_mul (by simpa only [uIcc_of_le hu] using hW)
  have hEq (u : ℝ) (hu : R≤u) := pratt_label_depth_residual_factor A E z hR₀ hu (hCont u hu)
    (fun t ht=>by
      rw [show z*A t/(t:ℂ)+E t=prattLabelDepthMean F t by unfold A E prattLabelDepthError; ring]
      exact pratt_label_depth_primitive_right_derivative_unrestricted F t (hR₀.trans ht.1).le)
    (hInt u hu)
  have hPr := pratt_label_depth_renewal_stability A E z hZ s R K hs hR hK hInt hEq hE
  let J := ‖A R‖+K/s
  have hJ : 0≤J := add_nonneg (norm_nonneg _) (div_nonneg hK hs.le)
  intro u hu
  have hU := hR₀.trans_le hu
  have hId : prattLabelDepthMean F u=z*A u/(u:ℂ)+E u := by unfold E A prattLabelDepthError; ring
  have hM : ‖z*A u/(u:ℂ)‖≤J*u^s := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU]
    have hb : ‖z‖*‖A u‖≤J*u^(s+1) :=
      (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hPr u hu)
    refine (div_le_div_of_nonneg_right hb hU.le).trans_eq ?_
    rw [Real.rpow_add hU,Real.rpow_one]
    field_simp [hU.ne']
    ring
  rw [hId]
  refine (norm_add_le _ _).trans ((add_le_add hM (hE u hu)).trans ?_)
  change J*u^s+K*u^s≤(J+K+1)*u^s
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (by positivity)

#print axioms pratt_label_depth_actual_renewal_stability
end
end Pratt
