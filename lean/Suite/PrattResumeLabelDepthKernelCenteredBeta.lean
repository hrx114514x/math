import Suite.PrattResumeLabelDepthMomentKernel
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 1250000

/-- Exact cancellation of the one-coordinate terms in the covariance
kernel, exposing only the mixed product of centered Beta powers. -/
theorem pratt_label_depth_kernel_centered_beta (z y : ℂ)
    (hz : 0<z.re) (hy : 0<y.re) (hd : z+y-z*y≠0) :
    prattLabelDepthMixedKernel z y-1=
      (z*y/(z+y-z*y))*(∫ t : ℝ in (0:ℝ)..1,
        ((t:ℂ)^(z-1)-1)*((1-(t:ℂ))^(y-1)-1)) := by
  let f (t : ℝ) := (t:ℂ)^(z-1)
  let g (t : ℝ) := (1-(t:ℂ))^(y-1)
  have h₁ : 0<(1:ℂ).re := by norm_num
  have hf : IntervalIntegrable f volume 0 1 := by
    simpa only [sub_self,Complex.cpow_zero,mul_one,f] using Complex.betaIntegral_convergent hz h₁
  have hg : IntervalIntegrable g volume 0 1 := by
    simpa only [sub_self,Complex.cpow_zero,one_mul,g] using Complex.betaIntegral_convergent h₁ hy
  have hfg : IntervalIntegrable (fun t=>f t*g t) volume 0 1 :=
    Complex.betaIntegral_convergent hz hy
  have hone : IntervalIntegrable (fun _ : ℝ=>(1:ℂ)) volume 0 1 := intervalIntegrable_const
  have hFl : (∫ t in (0:ℝ)..1, f t)=1/z := by
    simpa only [Complex.betaIntegral,f,sub_self,Complex.cpow_zero,mul_one] using
      Complex.betaIntegral_eval_one_right hz
  have hGl : (∫ t in (0:ℝ)..1, g t)=1/y := by
    have h := (Complex.betaIntegral_symm y 1).trans (Complex.betaIntegral_eval_one_right hy)
    simpa only [Complex.betaIntegral,g,sub_self,Complex.cpow_zero,one_mul] using h
  have hI : (∫ t : ℝ in (0:ℝ)..1,(f t-1)*(g t-1))=
      Complex.betaIntegral z y-1/z-1/y+1 := by
    simp_rw [show ∀ t : ℝ,(f t-1)*(g t-1)=(f t*g t-f t-g t)+1 by intro t; ring]
    rw [intervalIntegral.integral_add ((hfg.sub hf).sub hg) hone,
      intervalIntegral.integral_sub (hfg.sub hf) hg,intervalIntegral.integral_sub hfg hf,hFl,hGl]
    norm_num [Complex.betaIntegral,f,g]
  change prattLabelDepthMixedKernel z y-1=(z*y/(z+y-z*y))*(∫ t : ℝ in (0:ℝ)..1,(f t-1)*(g t-1))
  rw [hI]
  have hz₀ : z≠0 := by intro h; rw [h,Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hy₀ : y≠0 := by intro h; rw [h,Complex.zero_re] at hy; exact lt_irrefl _ hy
  have hG := Complex.Gamma_ne_zero_of_re_pos (show 0<(z+y).re by rw [Complex.add_re]; positivity)
  unfold prattLabelDepthMixedKernel
  rw [add_comm 1 z,add_comm 1 y,Complex.Gamma_add_one _ hz₀,Complex.Gamma_add_one _ hy₀,
    show (z*Complex.Gamma z)*(y*Complex.Gamma y)=(z*y)*(Complex.Gamma z*Complex.Gamma y) by ring,
    Complex.Gamma_mul_Gamma_eq_betaIntegral hz hy]
  field_simp [hG,hd,hz₀,hy₀] <;> ring

#print axioms pratt_label_depth_kernel_centered_beta
end
end Pratt
