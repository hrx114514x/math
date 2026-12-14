import Suite.PrattResumeLabelDepthKernelMixedQuotient
import Suite.PrattResumeLabelDepthIntegralLogProduct
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1300000

private theorem pratt_label_depth_phase_exp_quotient (c : ℂ) (hc : c≠0) :
    Tendsto (fun h : ℝ=>(Complex.exp ((h:ℂ)*c)-1)/(h:ℂ))
      (𝓝[≠] (0:ℝ)) (𝓝 c) := by
  have hF : Tendsto (fun h : ℝ=>(h:ℂ)*c) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hf : Continuous (fun h : ℝ=>(h:ℂ)*c) := by fun_prop
      have H := hf.tendsto (0:ℝ)
      simpa only [Complex.ofReal_zero,zero_mul] using H.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with h hh
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hh) hc
  have hE : Tendsto (fun a : ℂ=>(Complex.exp a-1)/a) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have H := (hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp 0))
    simpa only [Complex.exp_zero] using H.congr' (Eventually.of_forall fun z=>by rw [slope_def_field,sub_zero,Complex.exp_zero])
  have H := (hE.comp hF).mul_const c
  rw [one_mul] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with h hh
  dsimp only [Function.comp_apply]
  rw [mul_comm (h:ℂ) c,div_mul_eq_mul_div,mul_comm _ c,mul_div_mul_left _ _ hc]

theorem pratt_label_depth_covariance_kernel_limit :
    Tendsto (fun h : ℝ=>(prattLabelDepthMixedKernel
      (Complex.exp ((h:ℂ)*Complex.I)) (Complex.exp (-(h:ℂ)*Complex.I))-1)/(h:ℂ)^2)
      (𝓝[≠] (0:ℝ)) (𝓝 ((2-Real.pi^2/6:ℝ):ℂ)) := by
  let l := 𝓝[≠] (0:ℝ)
  let a (h : ℝ) := Complex.exp ((h:ℂ)*Complex.I)-1
  let b (h : ℝ) := Complex.exp ((h:ℂ)*(-Complex.I))-1
  have hQa := pratt_label_depth_phase_exp_quotient Complex.I Complex.I_ne_zero
  have hQb := pratt_label_depth_phase_exp_quotient (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  have hA₀ : Tendsto a l (𝓝 0) := by
    unfold a
    have H : ContinuousAt (fun h : ℝ=>Complex.exp ((h:ℂ)*Complex.I)-1) 0 := by fun_prop
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,sub_self] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hB₀ : Tendsto b l (𝓝 0) := by
    unfold b
    have H : ContinuousAt (fun h : ℝ=>Complex.exp ((h:ℂ)*(-Complex.I))-1) 0 := by fun_prop
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,sub_self] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hAa : ∀ᶠ h in l,a h≠0 := by
    filter_upwards [hQa.eventually (isOpen_ne.mem_nhds Complex.I_ne_zero)] with h hh
    intro hz
    simp only [a] at hz
    exact hh (by rw [hz,zero_div])
  have hBb : ∀ᶠ h in l,b h≠0 := by
    filter_upwards [hQb.eventually (isOpen_ne.mem_nhds (neg_ne_zero.mpr Complex.I_ne_zero))] with h hh
    intro hz
    simp only [b] at hz
    exact hh (by rw [hz,zero_div])
  have hA : Tendsto a l (𝓝[≠] (0:ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hA₀,hAa⟩
  have hB : Tendsto b l (𝓝[≠] (0:ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hB₀,hBb⟩
  have HQ := pratt_label_depth_kernel_mixed_quotient_limit a b hA hB
  rw [pratt_label_depth_log_product_complex_value] at HQ
  have hQa' : Tendsto (fun h : ℝ=>a h/(h:ℂ)) l (𝓝 Complex.I) := hQa
  have hQb' : Tendsto (fun h : ℝ=>b h/(h:ℂ)) l (𝓝 (-Complex.I)) := hQb
  have hE := HQ.mul (hQa'.mul hQb')
  rw [mul_neg,Complex.I_mul_I,neg_neg,mul_one] at hE
  refine hE.congr' ?_
  filter_upwards [hAa,hBb] with h ha hb
  have h1 : 1+a h=Complex.exp ((h:ℂ)*Complex.I) := by unfold a; ring
  have h2 : 1+b h=Complex.exp (-(h:ℂ)*Complex.I) := by unfold b; rw [mul_neg,neg_mul]; ring
  rw [h1,h2,div_mul_div_comm,←pow_two,div_mul_div_comm,mul_comm (a h*b h) ((h:ℂ)^2),mul_div_mul_right _ _ (mul_ne_zero ha hb)]

#print axioms pratt_label_depth_covariance_kernel_limit
end
end Pratt
