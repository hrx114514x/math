import Suite.PrattResumeLabelDepthPhaseMeanError
import Suite.PrattResumeLabelDepthFarVariance
import Suite.PrattResumeLabelDepthVarianceCoeffBound
import Suite.PrattResumeLabelDepthSqrtExponential
import Suite.PrattResumeLabelDepthGaussianVanishing
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_labels_depth_actual_gaussian (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    Tendsto (fun T : ℝ=>Real.sqrt T*∫ t in -Real.pi..Real.pi,
        prattLabelDepthMeanFourierError g (∑' q,g q*c q) T t) atTop (𝓝 0) := by
  let C := ∑' q,g q*c q
  let Ψ := prattLabelDepthMeanFourierError g C
  let B := 2/Real.log 2
  let k := 2/Real.pi^2
  have hk : 0<k := by unfold k; positivity
  have hB : 0≤B := by unfold B; positivity
  change Tendsto (fun T=>Real.sqrt T*∫ t in -Real.pi..Real.pi,Ψ T t) atTop (𝓝 0)
  refine pratt_label_depth_vanishing_gaussian_envelope Real.pi k Real.pi_pos.le hk Ψ
    (fun T _=>(pratt_label_depth_mean_fourier_continuous g C T).intervalIntegrable _ _) ?_
  intro δ hδ
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_near_variance H C
  obtain ⟨J,hJ,HJ⟩:=pratt_labels_depth_far_variance H C
  obtain ⟨M,hM,HM⟩:=pratt_labels_depth_variance_coeff_bound H C
  let Z := prattLabelDepthCircle
  have hZ (t : ℝ) : ‖Z t‖=1 := pratt_label_depth_circle_norm t
  have hZ₀ : Z 0=1 := by simp [Z,prattLabelDepthCircle]
  have hZRe (t : ℝ) : (Z t).re=Real.cos t := by
    unfold Z prattLabelDepthCircle
    simp [Complex.exp_re,Complex.mul_im,Complex.mul_re]
  have hZC : Continuous Z := by
    unfold Z prattLabelDepthCircle
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  let S : Set ℂ := {z | ‖z‖≤1 ∧ 7/8≤z.re}
  have hZt : Tendsto Z (𝓝 0) (𝓝[S] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [hZ₀] using (hZC.continuousAt (x:=0)).tendsto,?_⟩
    have hCos : Tendsto (fun t=>Real.cos t) (𝓝 0) (𝓝 1) := by
      simpa only [Real.cos_zero] using (Real.continuous_cos.continuousAt (x:=0)).tendsto
    filter_upwards [hCos.eventually (eventually_ge_nhds (by norm_num : (7/8:ℝ)<1))] with t ht
    exact ⟨(hZ t).le,(hZRe t).symm ▸ ht⟩
  have hΔ := pratt_labels_depth_variance_coefficient_at_one H c hTc g hg
  let D (t : ℝ) := |prattLabelVarianceLeading (Z t) g C|
  have hDt : Tendsto D (𝓝 0) (𝓝 0) := by
    have hD₀ : Tendsto (fun z=>prattLabelVarianceLeading z g C) (𝓝[S] 1) (𝓝 0) := by
      have H := hΔ.2
      change Tendsto (fun z=>prattLabelVarianceLeading z g C) (𝓝[S] 1)
        (𝓝 (prattLabelVarianceLeading 1 g C)) at H
      rw [hΔ.1] at H
      exact H
    simpa only [Function.comp_def,D,Real.norm_eq_abs,norm_zero] using (hD₀.comp hZt).norm
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, D t<δ^2/8 :=
    hDt.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨d,hd,HD⟩:=Metric.mem_nhds_iff.mp hSmall
  have hDS (t : ℝ) (ht : |t|<d) : D t≤δ^2/8 :=
    (HD (by simpa [Metric.mem_ball,Real.dist_eq] using ht)).le
  let τ (T : ℝ) := prattLabelDepthPrimeNormalizer (Real.exp T)
  have hτT : Tendsto (fun T=>|τ T-1|) atTop (𝓝 0) := by
    have hτ : Tendsto τ atTop (𝓝 1) :=
      (pratt_labels_conditional_prime_normalization H).comp Real.tendsto_exp_atTop
    simpa only [Real.norm_eq_abs,sub_self,norm_zero] using (hτ.sub_const 1).norm
  let E := min 1 (δ^2/(8*(C^2+1)))
  have hE : 0<E := lt_min (by norm_num) (by positivity)
  let η := min (1/16:ℝ) (k*d^2)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  let Q := Real.sqrt J+Real.sqrt K+Real.sqrt (2*(M+C^2))+10*B
  have hQ : 0≤Q := by unfold Q; positivity
  refine ⟨Q,η,hQ,hη,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually HK,Real.tendsto_exp_atTop.eventually HJ,
    pratt_labels_depth_mean_fourier_sqrt H,hτT.eventually (eventually_le_nhds hE),
    eventually_ge_atTop (0:ℝ)] with T HN HF HS HT hT
  intro t ht
  refine ⟨pratt_label_depth_mean_fourier_nonneg g C T t,?_⟩
  let U := Real.exp T
  let z := Z t
  let w := Real.exp (-T*k*t^2)
  let v := Real.exp (-η*T)
  have hw : 0≤w := (Real.exp_pos _).le
  have hv : 0≤v := (Real.exp_pos _).le
  have hAbs : |t|≤Real.pi := abs_le.mpr ht
  have hBnd : B*(2*T+6)/U≤10*B*v := by
    refine (pratt_label_depth_normalization_exp_bound T hT B hB).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by have hh := min_le_left (1/16:ℝ) (k*d^2); unfold η; linarith) hT)
  have H := HS g hg C t
  change Ψ T t≤Real.sqrt (prattLabelDepthCenteredCut g C U z)+B*(2*T+6)/U at H
  by_cases hn : 7/8≤z.re
  · let A := 2*(D t+C^2*|τ T-1|)
    have hA : 0≤A := by unfold A; positivity
    have HZ : prattLabelDepthCenteredCut g C U z≤
        A*(Real.exp (-T*(1-z.re)))^2+K*(Real.exp (-(1/5:ℝ)*T))^2 := by
      have H₀ := HN z (hZ t).le hn g hg
      change _≤A*(Real.exp (-(Real.log U)*(1-z.re)))^2+K*U^(-(2/5:ℝ)) at H₀
      unfold U at H₀
      rw [Real.log_exp,pratt_label_depth_exp_neg_rpow] at H₀
      rw [show (1/5:ℝ)= (2/5)/2 by norm_num,pratt_label_depth_exp_square]
      exact H₀
    have hSq := (Real.sqrt_le_sqrt HZ).trans
      (pratt_label_sqrt_quad_sum A K _ _ hA hK.le (Real.exp_pos _).le (Real.exp_pos _).le)
    have hGa : Real.exp (-T*(1-z.re))≤w := by
      simpa only [z,hZRe,w,neg_mul] using pratt_label_depth_cos_gaussian hAbs hT
    have hTail : Real.exp (-(1/5:ℝ)*T)≤v := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by have hh := min_le_left (1/16:ℝ) (k*d^2); unfold η; linarith) hT)
    have hRaw : Ψ T t≤Real.sqrt A*w+(Real.sqrt K+10*B)*v :=
      H.trans ((add_le_add (hSq.trans (add_le_add
        (mul_le_mul_of_nonneg_left hGa (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hTail (Real.sqrt_nonneg _)))) hBnd).trans_eq (by ring))
    by_cases hd' : |t|<d
    · have hAδ : A≤δ^2 := by
        have hE' : |τ T-1|≤δ^2/(8*(C^2+1)) := HT.trans (min_le_right _ _)
        have hB₂ : C^2*|τ T-1|≤δ^2/8 := by
          have hMul := mul_le_mul_of_nonneg_left hE' (sq_nonneg C)
          refine hMul.trans ?_
          refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
            (by positivity)).trans_eq ?_
          have hD₁ : 0<C^2+1 := by positivity
          field_simp [hD₁.ne']
          <;> ring
        unfold A
        linarith [hDS t hd',sq_nonneg δ]
      have hAδ' : Real.sqrt A≤δ := Real.sqrt_le_iff.mpr ⟨hδ.le,hAδ⟩
      have hQ₀ : Real.sqrt K+10*B≤Q := by unfold Q; linarith [Real.sqrt_nonneg J,Real.sqrt_nonneg (2*(M+C^2))]
      exact hRaw.trans (add_le_add (mul_le_mul_of_nonneg_right hAδ' hw)
        (mul_le_mul_of_nonneg_right hQ₀ hv))
    · have hAT : A≤2*(M+C^2) := by
        have hD₀ : D t≤M := HM z (hZ t).le hn g hg
        have hτ₀ : |τ T-1|≤1 := HT.trans (min_le_left _ _)
        unfold A
        have H₀ := mul_le_mul_of_nonneg_left hτ₀ (sq_nonneg C)
        rw [mul_one] at H₀
        linarith only [H₀,hD₀]
      have hGtail : w≤v := by
        have hs : d^2≤t^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hd.le (not_lt.mp hd') 2
        have hkT : η≤k*t^2 := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hs hk.le)
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hT (sub_nonneg.mpr hkT)])
      have hs : Real.sqrt A*w≤Real.sqrt (2*(M+C^2))*v :=
        mul_le_mul (Real.sqrt_le_sqrt hAT) hGtail hw (Real.sqrt_nonneg _)
      have hQ₀ : Real.sqrt (2*(M+C^2))*v+(Real.sqrt K+10*B)*v≤Q*v := by
        unfold Q
        nlinarith only [mul_nonneg (Real.sqrt_nonneg J) hv]
      exact (hRaw.trans ((add_le_add_right hs _).trans hQ₀)).trans
        (le_add_of_nonneg_left (mul_nonneg hδ.le hw))
  · have HZ := HF z (hZ t).le (le_of_not_ge hn) g hg
    have HZ' : prattLabelDepthCenteredCut g C U z≤J*(Real.exp (-(1/16:ℝ)*T))^2 := by
      change _≤J*U^(-(1/8:ℝ)) at HZ
      unfold U at HZ
      rw [pratt_label_depth_exp_neg_rpow] at HZ
      rw [show (1/16:ℝ)=(1/8)/2 by norm_num,pratt_label_depth_exp_square]
      exact HZ
    have hSq := (Real.sqrt_le_sqrt HZ').trans_eq (by
      rw [Real.sqrt_mul hJ.le,Real.sqrt_sq (Real.exp_pos _).le])
    have hTail : Real.exp (-(1/16:ℝ)*T)≤v :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hT)
    have hQ₀ : (Real.sqrt J+10*B)*v≤Q*v := by
      unfold Q
      nlinarith only [mul_nonneg (Real.sqrt_nonneg K) hv,mul_nonneg (Real.sqrt_nonneg (2*(M+C^2))) hv]
    exact (H.trans ((add_le_add (hSq.trans (mul_le_mul_of_nonneg_left hTail (Real.sqrt_nonneg _))) hBnd).trans
      ((show Real.sqrt J*v+10*B*v=(Real.sqrt J+10*B)*v by ring).trans_le hQ₀))).trans
      (le_add_of_nonneg_left (mul_nonneg hδ.le hw))

#print axioms pratt_labels_depth_actual_gaussian
end
end Pratt
