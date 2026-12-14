import Suite.PrattResumeLabelDepthPhaseVarianceApprox
import Suite.PrattResumeLabelDepthNearAll
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelDepthAngle (h : ℝ) : ℂ := Complex.exp ((h:ℂ)*Complex.I)

def prattLabelDepthDephase (u h : ℝ) : ℂ := Complex.exp ((-(Real.log u*h):ℝ)*Complex.I)

def prattLabelDepthPhaseMean (u h : ℝ) : ℂ :=
  prattLabelDepthDephase u h*
    prattLabelPrimeEmpiricalMean (prattLabelDepthRootPhase (prattLabelDepthAngle h) (fun _=>1)) u

def prattLabelDepthPhaseMeanModel (u h : ℝ) : ℂ :=
  prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1)*
    Complex.exp ((prattLabelDepthAngle h-1-(h:ℂ)*Complex.I)*(Real.log u:ℂ))

theorem pratt_labels_depth_phase_mean_model (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,∀ h : ℝ,7/8≤(prattLabelDepthAngle h).re →
      ‖prattLabelDepthPhaseMean u h-prattLabelDepthPhaseMeanModel u h‖≤K*u^(-(2/5:ℝ)) := by
  obtain ⟨K,hK,HK⟩ := pratt_labels_depth_prime_phase_moments H
  refine ⟨K,hK,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℝ)] with u hKu hu
  intro h hh
  have hu₀ : 0<u := by linarith
  have hA : ‖prattLabelDepthAngle h‖≤1 := (pratt_label_depth_phase_norm_one _).le
  have hG : ∀ q : ℕ,q.Prime→|(1:ℝ)|≤1 := by intros; norm_num
  have hMain := (hKu _ _ hA hA hh hh _ _ hG hG).1
  have he : prattLabelDepthPhaseMeanModel u h=
      prattLabelDepthDephase u h*
        (prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1)*(u:ℂ)^(prattLabelDepthAngle h-1)) := by
    unfold prattLabelDepthPhaseMeanModel prattLabelDepthDephase
    rw [←pratt_label_depth_factor_eq_cpow _ hu₀]
    unfold prattLabelDepthFactor
    rw [show (prattLabelDepthAngle h-1-(h:ℂ)*Complex.I)*(Real.log u:ℂ)=
        ((-(Real.log u*h):ℝ):ℂ)*Complex.I+(prattLabelDepthAngle h-1)*(Real.log u:ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  rw [prattLabelDepthPhaseMean,he,←mul_sub,prattLabelDepthDephase,norm_mul,pratt_label_depth_phase_norm_one,one_mul]
  exact hMain

theorem pratt_label_depth_phase_model_local_amplitude_bound (H : PrattLabelsExternalH) :
    ∃ B : ℝ,0<B ∧ ∀ᶠ h : ℝ in 𝓝 0, ‖prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1)‖≤B := by
  have hg : ∀ q : ℕ,q.Prime→|(1:ℝ)|≤1 := by intros; norm_num
  let S := {z : ℂ | ‖z‖≤1 ∧ 7/8≤z.re}
  have hS : (1:ℂ)∈S := by norm_num [S]
  have hC : ContinuousOn (fun z=>prattLabelDepthAmplitude z (fun _=>1)) S :=
    continuous_id.continuousOn.mul (pratt_labels_depth_leading_coefficient_continuous H _ hg)
  have hZ : Tendsto prattLabelDepthAngle (𝓝 0) (𝓝[S] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hE : Continuous prattLabelDepthAngle := by unfold prattLabelDepthAngle; fun_prop
    refine ⟨?_,?_⟩
    · simpa only [prattLabelDepthAngle,Complex.ofReal_zero,zero_mul,Complex.exp_zero] using (hE.tendsto 0)
    · filter_upwards [pratt_label_depth_phase_re_near_one] with h hh
      exact ⟨(pratt_label_depth_phase_norm_one _).le,hh⟩
  have hA := (hC 1 hS).tendsto.comp hZ
  let B := ‖prattLabelDepthAmplitude 1 (fun _=>1)‖+1
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [hA.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))] with h hh
  have h' : ‖prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1)-
      prattLabelDepthAmplitude 1 (fun _=>1)‖<1 := by simpa only [Function.comp_apply,Metric.mem_ball,dist_eq_norm] using hh
  have hN := norm_sub_le_norm_sub_add_norm_sub (prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1))
    (prattLabelDepthAmplitude 1 (fun _=>1)) 0
  simp only [sub_zero] at hN
  unfold B
  linarith

theorem pratt_label_depth_phase_model_step (u v h B : ℝ)
    (hu : 1≤u) (huv : u≤v) (hvu : v≤2*u) (hh : |h|≤1/2)
    (hB : ‖prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1)‖≤B) :
    ‖prattLabelDepthPhaseMeanModel v h-prattLabelDepthPhaseMeanModel u h‖≤6*B*h^2 := by
  let a := prattLabelDepthAngle h-1-(h:ℂ)*Complex.I
  let W := prattLabelDepthAmplitude (prattLabelDepthAngle h) (fun _=>1)
  let w := a*((Real.log v-Real.log u:ℝ):ℂ)
  have hu₀ : 0<u := by linarith
  have hv₀ : 0<v := hu₀.trans_le huv
  have huL : 0≤Real.log u := Real.log_nonneg hu
  have ha : ‖a‖≤3*h^2 := pratt_label_imaginary_exp_square_remainder h
  have haR : a.re≤0 := by
    have H := (le_abs_self ((prattLabelDepthAngle h).re)).trans
      ((Complex.abs_re_le_norm _).trans (pratt_label_depth_phase_norm_one h).le)
    unfold a
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
    linarith
  have hlog : 0≤Real.log v-Real.log u := sub_nonneg.mpr (Real.log_le_log hu₀ huv)
  have hLt : Real.log v-Real.log u≤1 := by
    rw [←Real.log_div hv₀.ne' hu₀.ne']
    have H := Real.log_le_log (show 0<v/u by positivity) ((div_le_iff₀ hu₀).mpr hvu)
    exact H.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hw : ‖w‖≤3*h^2 := by
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    exact (mul_le_mul ha hLt hlog (by positivity)).trans_eq (by ring)
  have hh' : h^2≤1/4 := by
    have H := pow_le_pow_left₀ (abs_nonneg h) hh 2
    rw [sq_abs] at H
    norm_num at H ⊢
    exact H
  have hw' : ‖w‖≤1 := hw.trans (by linarith)
  have hE : ‖Complex.exp w-1‖≤2*‖w‖ := by
    have H := Complex.norm_exp_sub_one_sub_id_le hw'
    have H' := norm_sub_le_norm_sub_add_norm_sub (Complex.exp w-1) w 0
    simp only [sub_zero] at H'
    refine H'.trans ((add_le_add_right H _).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hw' (norm_nonneg w)]
  have hU : ‖Complex.exp (a*(Real.log u:ℂ))‖≤1 := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg haR huL)
  have he : prattLabelDepthPhaseMeanModel v h-prattLabelDepthPhaseMeanModel u h=
      W*Complex.exp (a*(Real.log u:ℂ))*(Complex.exp w-1) := by
    unfold prattLabelDepthPhaseMeanModel
    change W*Complex.exp (a*(Real.log v:ℂ))-W*Complex.exp (a*(Real.log u:ℂ))=_
    rw [show a*(Real.log v:ℂ)=a*(Real.log u:ℂ)+w by unfold w; push_cast; ring,Complex.exp_add]
    ring
  have hB₀ : 0≤B := (norm_nonneg _).trans hB
  rw [he,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul hB hU (norm_nonneg _) hB₀) (hE.trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))) (norm_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms pratt_labels_depth_phase_mean_model
#print axioms pratt_label_depth_phase_model_step
end
end Pratt
