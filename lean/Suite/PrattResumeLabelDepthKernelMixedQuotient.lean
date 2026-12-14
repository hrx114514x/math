import Suite.PrattResumeLabelDepthBetaMixedLimit
import Suite.PrattResumeLabelDepthKernelCenteredBeta
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_depth_kernel_mixed_quotient_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (a b : ι→ℂ)
    (ha : Tendsto a l (𝓝[≠] (0:ℂ))) (hb : Tendsto b l (𝓝[≠] (0:ℂ))) :
    Tendsto (fun i=>(prattLabelDepthMixedKernel (1+a i) (1+b i)-1)/(a i*b i)) l
      (𝓝 (∫ t : ℝ in (0:ℝ)..1,(Real.log t:ℂ)*(Real.log (1-t):ℂ))) := by
  let z (i : ι) := 1+a i
  let y (i : ι) := 1+b i
  let d (i : ι) := z i+y i-z i*y i
  let f (i : ι) (t : ℝ) := (((t:ℂ)^(a i)-1)/(a i))*(((1-(t:ℂ))^(b i)-1)/(b i))
  have hz : Tendsto z l (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (ha.mono_right nhdsWithin_le_nhds : Tendsto a l (𝓝 0))
  have hy : Tendsto y l (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hb.mono_right nhdsWithin_le_nhds : Tendsto b l (𝓝 0))
  have hd : Tendsto d l (𝓝 1) := by
    simpa only [one_mul,add_sub_cancel_right] using (hz.add hy).sub (hz.mul hy)
  have hP : Tendsto (fun i=>z i*y i/d i) l (𝓝 1) := by
    simpa only [one_mul,div_one] using (hz.mul hy).div hd one_ne_zero
  have hi := (hP.mul (pratt_label_depth_centered_beta_integral_limit a b ha hb))
  simp only [one_mul] at hi
  refine hi.congr' ?_
  have hz' := (Complex.continuous_re.tendsto 1).comp hz
  have hy' := (Complex.continuous_re.tendsto 1).comp hy
  filter_upwards [hz'.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re)),
    hy'.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re)),
    hd.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ)≠0))] with i hzᵢ hyᵢ hdᵢ
  dsimp only [Function.comp_apply,mem_Ioi] at hzᵢ hyᵢ
  rw [pratt_label_depth_kernel_centered_beta _ _ hzᵢ hyᵢ hdᵢ]
  have hzE : z i-1=a i := by unfold z; ring
  have hyE : y i-1=b i := by unfold y; ring
  rw [hzE,hyE]
  change (z i*y i/d i)*(∫ t : ℝ in (0:ℝ)..1,f i t)=_
  unfold f
  simp_rw [div_mul_div_comm,intervalIntegral.integral_div]
  ring

#print axioms pratt_label_depth_kernel_mixed_quotient_limit
end
end Pratt
