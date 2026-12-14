import Suite.PrattResumeLabelDepthBetaPowerBound
import Suite.PrattResumeLabelDepthKernelCenteredBeta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1550000

theorem pratt_label_depth_centered_beta_integral_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (a b : ι→ℂ)
    (ha : Tendsto a l (𝓝[≠] (0:ℂ))) (hb : Tendsto b l (𝓝[≠] (0:ℂ))) :
    Tendsto (fun i=>(∫ t : ℝ in (0:ℝ)..1,
      (((t:ℂ)^(a i)-1)/(a i))*(((1-(t:ℂ))^(b i)-1)/(b i)))) l
      (𝓝 (∫ t : ℝ in (0:ℝ)..1,(Real.log t:ℂ)*(Real.log (1-t):ℂ))) := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let e : ℂ := 5/8
  let Q (t : ℝ) := (t:ℂ)^(e-1)*(1-(t:ℂ))^(e-1)
  have he : 0<e.re := by norm_num [e,Complex.div_re]
  have hQ : Integrable Q μ :=
    (Complex.betaIntegral_convergent he he).1.mono_set (Ioo_subset_Ioc_self)
  have hQA (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : ‖Q t‖=t^(-(3/8:ℝ))*(1-t)^(-(3/8:ℝ)) := by
    have ht' : 0<1-t := by linarith [ht.2]
    unfold Q
    rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.norm_cpow_eq_rpow_re_of_pos ht']
    norm_num [e,Complex.sub_re,Complex.div_re]
  have hNorm : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hSa : ∀ᶠ i in l,‖a i‖≤1/4 ∧ a i≠0 := by
    have HA := ha.mono_right nhdsWithin_le_nhds
    have h₁ := HA.eventually (Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0<(1/4:ℝ)))
    have h₂ := ha.eventually self_mem_nhdsWithin
    filter_upwards [h₁,h₂] with i hi hj
    exact ⟨le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hi),by simpa using hj⟩
  have hSb : ∀ᶠ i in l,‖b i‖≤1/4 ∧ b i≠0 := by
    have HB := hb.mono_right nhdsWithin_le_nhds
    have h₁ := HB.eventually (Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0<(1/4:ℝ)))
    have h₂ := hb.eventually self_mem_nhdsWithin
    filter_upwards [h₁,h₂] with i hi hj
    exact ⟨le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hi),by simpa using hj⟩
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo]
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun t=>256*‖Q t‖)
  · filter_upwards with i
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [hSa,hSb] with i hi hj
    filter_upwards [hNorm] with t ht
    rw [norm_mul,hQA t ht,←Complex.ofReal_one,←Complex.ofReal_sub]
    have ht' : 0<1-t := by linarith [ht.2]
    have ht'' : 1-t<1 := by linarith [ht.1]
    have h₁ := pratt_label_depth_power_quotient_bound t ht.1 ht.2 (a i) hi.1 hi.2
    have h₂ := pratt_label_depth_power_quotient_bound (1-t) ht' ht'' (b i) hj.1 hj.2
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _))).trans_eq (by ring)
  · exact hQ.norm.const_mul 256
  · filter_upwards [hNorm] with t ht
    rw [←Complex.ofReal_one,←Complex.ofReal_sub]
    have ht' : 0<1-t := by linarith [ht.2]
    exact ((pratt_label_depth_power_quotient_limit t ht.1).comp ha).mul
      ((pratt_label_depth_power_quotient_limit (1-t) ht').comp hb)

#print axioms pratt_label_depth_centered_beta_integral_limit
end
end Pratt
