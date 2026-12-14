import Suite.PrattResumeLabelDepthNearSecondMoment
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelDepthMixedKernel (z y : ℂ) : ℂ :=
  Complex.Gamma (1+z)*Complex.Gamma (1+y)/((z+y-z*y)*Complex.Gamma (z+y))

def prattLabelDepthAmplitude (z : ℂ) (g : ℕ→ℝ) : ℂ :=
  z*prattLabelDepthLeadingCoefficient z (prattLabelDepthGenerating z g)

theorem pratt_label_depth_generating_conj (z : ℂ) (g : ℕ→ℝ) (p : ℕ) :
    prattLabelDepthGenerating (star z) g p=star (prattLabelDepthGenerating z g p) := by
  unfold prattLabelDepthGenerating
  change _=starRingEnd ℂ _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  simp [map_mul,map_pow,Complex.conj_ofReal]

theorem pratt_label_depth_amplitude_conj (z : ℂ) (g : ℕ→ℝ) :
    prattLabelDepthAmplitude (star z) g=star (prattLabelDepthAmplitude z g) := by
  let F := prattLabelDepthGenerating z g
  let F' := prattLabelDepthGenerating (star z) g
  have hF : F'=fun p=>star (F p) := funext (pratt_label_depth_generating_conj z g)
  have hR (u : ℝ) : prattLabelDepthMean F' u=star (prattLabelDepthMean F u) := by
    unfold prattLabelDepthMean
    rw [hF]
    change _=starRingEnd ℂ _
    have hU : starRingEnd ℂ (Real.exp (-u):ℂ)=(Real.exp (-u):ℂ) := Complex.conj_ofReal _
    rw [map_mul,hU,map_sum]
    rfl
  have hP (u : ℝ) : prattLabelDepthPrimitive F' u=star (prattLabelDepthPrimitive F u) := by
    rw [hF]
    apply Complex.ext
    · simp [prattLabelDepthPrimitive,Complex.star_def]
    · simp [prattLabelDepthPrimitive,Complex.star_def,prattLabelRenewalProfile,prattLabelExpPrimeSum,
        Finset.sum_neg_distrib,mul_neg,intervalIntegral.integral_neg]
  have hE (u : ℝ) : prattLabelDepthError (star z) F' u=star (prattLabelDepthError z F u) := by
    unfold prattLabelDepthError
    rw [hR,hP]
    change _=starRingEnd ℂ _
    simp [map_sub,map_div₀,map_mul,Complex.conj_ofReal]
  have hW (u : ℝ) : prattLabelDepthFactor (-star z) u=star (prattLabelDepthFactor (-z) u) := by
    unfold prattLabelDepthFactor
    change _=starRingEnd ℂ _
    rw [←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal]
    rfl
  have hC : prattLabelDepthLeadingCoefficient (star z) F'=
      star (prattLabelDepthLeadingCoefficient z F) := by
    unfold prattLabelDepthLeadingCoefficient
    rw [hW,hP]
    change _=starRingEnd ℂ _
    rw [map_add,map_mul,←integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hW,hE,map_mul]
    rfl
  change star z*prattLabelDepthLeadingCoefficient (star z) F'=
    star (z*prattLabelDepthLeadingCoefficient z F)
  rw [hC,star_mul, mul_comm]

theorem pratt_label_depth_mixed_kernel_coeff (z w : ℂ)
    (hz : ‖z‖≤1) (hw : ‖w‖≤1) (hZ : 7/8≤z.re) (hW : 7/8≤w.re) (g h : ℕ→ℝ) :
    prattLabelDepthNearSecondCoeff z w g h=
      prattLabelDepthAmplitude z g*prattLabelDepthAmplitude (star w) h*
        prattLabelDepthMixedKernel z (star w) := by
  let y := star w
  have hy : y.re=w.re := by unfold y; rw [Complex.star_def,Complex.conj_re]
  have hzY : 7/4≤(z+y).re := by rw [Complex.add_re,hy]; linarith
  have hz₀ : z+y≠0 := by intro e; rw [e,Complex.zero_re] at hzY; norm_num at hzY
  have hg₀ : Complex.Gamma (z+y)≠0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hm : (z*y).re≤1 := by
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul,show ‖y‖=‖w‖ by unfold y; exact norm_star w]
    exact (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hd₀ : z+y-z*y≠0 := by
    have hn : 0<(z+y-z*y).re := by rw [Complex.sub_re]; linarith
    intro he; rw [he,Complex.zero_re] at hn; exact (lt_irrefl _ hn)
  unfold prattLabelDepthNearSecondCoeff prattLabelDepthNearPairCoeff prattLabelDepthMixedKernel
  rw [pratt_label_depth_amplitude_conj]
  unfold prattLabelDepthAmplitude
  rw [star_mul]
  dsimp only
  rw [show 1+star w+z=z+star w+1 by ring,Complex.Gamma_add_one _ hz₀]
  dsimp [y] at *
  field_simp [hd₀,hg₀,hz₀] <;> ring

theorem pratt_label_depth_mixed_kernel_axes (z : ℂ) (hz : 0<z.re) :
    prattLabelDepthMixedKernel z 1=1 ∧ prattLabelDepthMixedKernel 1 z=1 := by
  have hz₁ : 0<(z+1).re := by simp [Complex.add_re]; linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hz₁
  have h2 : Complex.Gamma (1+(1:ℂ))=1 := by
    rw [Complex.Gamma_add_one _ one_ne_zero,Complex.Gamma_one,mul_one]
  constructor
  · unfold prattLabelDepthMixedKernel
    rw [h2,mul_one,show z+1-z*1=1 by ring,one_mul,add_comm (1:ℂ) z,div_self hG]
  · unfold prattLabelDepthMixedKernel
    rw [h2,one_mul,show 1+z-1*z=1 by ring,one_mul,div_self]
    exact Complex.Gamma_ne_zero_of_re_pos (by rw [add_comm]; exact hz₁)

#print axioms pratt_label_depth_amplitude_conj
#print axioms pratt_label_depth_mixed_kernel_coeff
#print axioms pratt_label_depth_mixed_kernel_axes
end
end Pratt
