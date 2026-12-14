import Suite.PrattResumeLabelDepthEmpiricalCovAlgebra
import Suite.PrattResumeLabelDepthFiniteDifference
import Suite.PrattResumeLabelDepthCoefficientAtOne
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_depth_phase_norm_one (h : ℝ) : ‖Complex.exp ((h:ℂ)*Complex.I)‖=1 := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  simp

theorem pratt_label_depth_phase_re_near_one : ∀ᶠ h : ℝ in 𝓝 0,
    7/8≤(Complex.exp ((h:ℂ)*Complex.I)).re := by
  have h : Continuous (fun h : ℝ=>(Complex.exp ((h:ℂ)*Complex.I)).re) := by fun_prop
  have H := h.tendsto (0:ℝ)
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.one_re] at H
  exact H.eventually (Ici_mem_nhds (by norm_num))

theorem pratt_label_depth_phase_quotient_identity (T h : ℝ) (p : ℕ) :
    prattLabelDepthCenteredPhaseQuotient T h p=
      (Complex.exp ((-(T*h):ℝ)*Complex.I)*
        prattLabelDepthRootPhase (Complex.exp ((h:ℂ)*Complex.I)) (fun _=>1) p-
        prattLabelDepthRootPhase 1 (fun _=>1) p)/((h:ℂ)*Complex.I) := by
  unfold prattLabelDepthCenteredPhaseQuotient prattLabelDepthRootPhase prattLabelCenteredDepthGenGlobal
  have hV : prattLabelDepthGenerating 1 (fun _=>1) p=(vertices p:ℂ) := by
    rw [pratt_label_depth_generating_one,←pratt_down_words_label_sum,←pratt_down_words_card]
    simp
  rw [hV,←mul_div_assoc,←sub_div,div_div,mul_comm (Real.log (p:ℝ):ℂ)]

theorem pratt_labels_depth_phase_quotient_variance_approx (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,∀ h : ℝ, h≠0→
      7/8≤(Complex.exp ((h:ℂ)*Complex.I)).re →
      let z := Complex.exp ((h:ℂ)*Complex.I)
      let Q := prattLabelDepthCenteredPhaseQuotient (Real.log u) h
      ‖prattLabelPrimeEmpiricalCov Q Q u-
        prattLabelDepthAmplitude z (fun _=>1)*prattLabelDepthAmplitude (star z) (fun _=>1)*
          (u:ℂ)^(z+star z-2)*((prattLabelDepthMixedKernel z (star z)-1)/(h:ℂ)^2)‖≤
        K*u^(-(2/5:ℝ))/h^2 := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_phase_covariance H
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℝ)] with u HKu hu
  intro h hh hz z Q
  let a := Complex.exp ((-(Real.log u*h):ℝ)*Complex.I)
  let b := (h:ℂ)*Complex.I
  let F := prattLabelDepthRootPhase z (fun _=>1)
  let G := prattLabelDepthRootPhase 1 (fun _=>1)
  let M := prattLabelDepthAmplitude z (fun _=>1)*prattLabelDepthAmplitude (star z) (fun _=>1)*
          (u:ℂ)^(z+star z-2)*(prattLabelDepthMixedKernel z (star z)-1)
  let ε := K*u^(-(2/5:ℝ))
  have hza : ‖z‖≤1 := (pratt_label_depth_phase_norm_one h).le
  have ha : ‖a‖=1 := pratt_label_depth_phase_norm_one _
  have ha' : a*star a=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  have hb₀ : b≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hh) Complex.I_ne_zero
  have hb : ‖b‖=|h| := by
    unfold b
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hb' : b⁻¹*star b⁻¹=((1/h^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_inv,hb,inv_pow,sq_abs]
    norm_num [one_div]
  have hg : ∀ q : ℕ,q.Prime→|(1:ℝ)|≤1 := by intros; norm_num
  have hFF : ‖prattLabelPrimeEmpiricalCov F F u-M‖≤ε := HKu z z hza hza hz hz _ _ hg hg
  have hZp : 0<z.re := by change 7/8≤z.re at hz; linarith
  have hZs : 0<(star z).re := by rw [Complex.star_def,Complex.conj_re]; exact hZp
  have hFG : ‖prattLabelPrimeEmpiricalCov F G u‖≤ε := by
    have H := HKu z 1 hza (by simp) hz (by norm_num) _ _ hg hg
    simpa only [star_one,(pratt_label_depth_mixed_kernel_axes z hZp).1,sub_self,mul_zero,sub_zero] using H
  have hGF : ‖prattLabelPrimeEmpiricalCov G F u‖≤ε := by
    have H := HKu 1 z (by simp) hza (by norm_num) hz _ _ hg hg
    simpa only [(pratt_label_depth_mixed_kernel_axes (star z) hZs).2,sub_self,mul_zero,sub_zero] using H
  have hGG : ‖prattLabelPrimeEmpiricalCov G G u‖≤ε := by
    have H := HKu 1 1 (by simp) (by simp) (by norm_num) (by norm_num) _ _ hg hg
    simpa only [star_one,(pratt_label_depth_mixed_kernel_axes 1 (by norm_num)).1,
      sub_self,mul_zero,sub_zero] using H
  have hQ : Q=fun p=>(a*F p-G p)/b := funext (pratt_label_depth_phase_quotient_identity _ _)
  rw [hQ,pratt_label_empirical_cov_quotient_decompose,ha',hb',one_mul]
  rw [show prattLabelDepthAmplitude z (fun _=>1)*prattLabelDepthAmplitude (star z) (fun _=>1)*
    (u:ℂ)^(z+star z-2)*((prattLabelDepthMixedKernel z (star z)-1)/(h:ℂ)^2)=
      ((1/h^2:ℝ):ℂ)*M by unfold M; push_cast; ring]
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hA1 : ‖a*prattLabelPrimeEmpiricalCov F G u‖≤ε := by rw [norm_mul,ha,one_mul]; exact hFG
  have hA2 : ‖star a*prattLabelPrimeEmpiricalCov G F u‖≤ε := by rw [norm_mul,norm_star,ha,one_mul]; exact hGF
  have hEt : ‖prattLabelPrimeEmpiricalCov F F u+prattLabelPrimeEmpiricalCov G G u-
      a*prattLabelPrimeEmpiricalCov F G u-star a*prattLabelPrimeEmpiricalCov G F u-M‖≤4*ε := by
    rw [show prattLabelPrimeEmpiricalCov F F u+prattLabelPrimeEmpiricalCov G G u-
      a*prattLabelPrimeEmpiricalCov F G u-star a*prattLabelPrimeEmpiricalCov G F u-M=
      (((prattLabelPrimeEmpiricalCov F F u-M)+prattLabelPrimeEmpiricalCov G G u)-
        a*prattLabelPrimeEmpiricalCov F G u)-star a*prattLabelPrimeEmpiricalCov G F u by ring]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hFF hGG)) hA1)) hA2)).trans_eq ?_
    ring
  exact (mul_le_mul_of_nonneg_left hEt (by positivity)).trans_eq (by unfold ε; ring)

#print axioms pratt_labels_depth_phase_quotient_variance_approx
end
end Pratt
