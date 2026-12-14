import Suite.PrattResumeLabelDepthPhaseVarianceApprox
import Suite.PrattResumeLabelDepthKernelPhaseLimit
import Suite.PrattResumeLabelDepthNearAll
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1650000

def prattLabelDepthPhaseStep (u : ℝ) : ℝ := u^(-(1/10:ℝ))

def prattLabelDepthPhaseStepZ (u : ℝ) : ℂ :=
  Complex.exp ((prattLabelDepthPhaseStep u:ℂ)*Complex.I)

theorem pratt_label_depth_phase_step_punctured :
    Tendsto prattLabelDepthPhaseStep atTop (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_rpow_neg_atTop (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  exact ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)

theorem pratt_label_depth_phase_stepZ_conj (u : ℝ) :
    star (prattLabelDepthPhaseStepZ u)=Complex.exp (-(prattLabelDepthPhaseStep u:ℂ)*Complex.I) := by
  unfold prattLabelDepthPhaseStepZ
  rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]

theorem pratt_label_depth_phase_diagonal_power_limit :
    Tendsto (fun u : ℝ=>(u:ℂ)^(prattLabelDepthPhaseStepZ u+star (prattLabelDepthPhaseStepZ u)-2))
      atTop (𝓝 1) := by
  let h := prattLabelDepthPhaseStep
  let z := prattLabelDepthPhaseStepZ
  let k (u : ℝ) := (z u+star (z u)-2)*(Real.log u:ℂ)
  have hLog := (isLittleO_log_rpow_atTop (r:=1/10) (by norm_num)).bound (by norm_num : 0<(1:ℝ))
  have hK : Tendsto k atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun u : ℝ=>6*u^(-(1/10:ℝ))) atTop (𝓝 0) by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0<(1/10:ℝ))).const_mul (6:ℝ))
      (Eventually.of_forall (fun _=>norm_nonneg _))
    filter_upwards [hLog,eventually_ge_atTop (1:ℝ)] with u hlog hu
    have hup : 0<u := by linarith
    have hLog₀ : 0≤Real.log u := Real.log_nonneg hu
    have hR₁ := pratt_label_imaginary_exp_square_remainder (h u)
    have hR₂ := pratt_label_imaginary_exp_square_remainder (-h u)
    have hZ : ‖z u+star (z u)-2‖≤6*(h u)^2 := by
      rw [show z u+star (z u)-2=
        (Complex.exp ((h u:ℂ)*Complex.I)-1-(h u:ℂ)*Complex.I)+
          (Complex.exp ((-h u:ℝ)*Complex.I)-1-((-h u:ℝ):ℂ)*Complex.I) by
        have hc : star (z u)=Complex.exp ((-h u:ℝ)*Complex.I) := by
          change star (prattLabelDepthPhaseStepZ u)=_
          rw [pratt_label_depth_phase_stepZ_conj]
          push_cast
          rfl
        rw [hc,show z u=Complex.exp ((h u:ℂ)*Complex.I) by rfl]
        push_cast
        ring]
      exact (norm_add_le _ _).trans ((add_le_add hR₁ hR₂).trans_eq (by ring))
    unfold k
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hLog₀]
    have hlog' : Real.log u≤u^(1/10:ℝ) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hLog₀,
        abs_of_nonneg (Real.rpow_nonneg hup.le _),one_mul] using hlog
    refine (mul_le_mul hZ hlog' hLog₀ (by positivity)).trans_eq ?_
    change 6*(u^(-(1/10:ℝ)))^2*u^(1/10:ℝ)=_
    rw [←Real.rpow_natCast (u^(-(1/10:ℝ))) 2,←Real.rpow_mul hup.le,mul_assoc,←Real.rpow_add hup]
    congr 1
    norm_num
  have hE := (Complex.continuous_exp.tendsto 0).comp hK
  rw [Complex.exp_zero] at hE
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  change Complex.exp (k u)=(u:ℂ)^(z u+star (z u)-2)
  symm
  exact pratt_label_depth_factor_eq_cpow _ (show 0<u by linarith) |>.symm

theorem pratt_label_depth_phase_amplitude_limit (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) :
    Tendsto (fun u : ℝ=>prattLabelDepthAmplitude (prattLabelDepthPhaseStepZ u) (fun _=>1))
      atTop (𝓝 ((∑' q,c q:ℝ):ℂ)) := by
  have hG : ∀ q : ℕ,q.Prime→|(1:ℝ)|≤1 := by intros; norm_num
  let S := {z : ℂ | ‖z‖≤1 ∧ 7/8≤z.re}
  have hS : (1:ℂ)∈S := by norm_num [S]
  have hC : ContinuousOn (fun z=>prattLabelDepthAmplitude z (fun _=>1)) S :=
    continuous_id.continuousOn.mul (pratt_labels_depth_leading_coefficient_continuous H _ hG)
  have hZ : Tendsto prattLabelDepthPhaseStepZ atTop (𝓝[ S ] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h : Tendsto prattLabelDepthPhaseStep atTop (𝓝 0) :=
      pratt_label_depth_phase_step_punctured.mono_right nhdsWithin_le_nhds
    have hE : Continuous (fun v : ℝ=>Complex.exp ((v:ℂ)*Complex.I)) := by fun_prop
    refine ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero] using (hE.tendsto 0).comp h
    · filter_upwards [h.eventually pratt_label_depth_phase_re_near_one] with u hu
      exact ⟨(pratt_label_depth_phase_norm_one _).le,hu⟩
  have H₀ := (hC 1 hS).tendsto.comp hZ
  have he : prattLabelDepthAmplitude 1 (fun _=>1)=((∑' q,c q:ℝ):ℂ) := by
    unfold prattLabelDepthAmplitude
    rw [one_mul,pratt_labels_depth_leading_coefficient_at_one H c hTc _ hG]
    simp only [one_mul]
  rwa [he] at H₀

theorem pratt_labels_depth_phase_variance_model_limit (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) :
    Tendsto (fun u : ℝ=>
      prattLabelDepthAmplitude (prattLabelDepthPhaseStepZ u) (fun _=>1)*
      prattLabelDepthAmplitude (star (prattLabelDepthPhaseStepZ u)) (fun _=>1)*
      (u:ℂ)^(prattLabelDepthPhaseStepZ u+star (prattLabelDepthPhaseStepZ u)-2)*
      ((prattLabelDepthMixedKernel (prattLabelDepthPhaseStepZ u) (star (prattLabelDepthPhaseStepZ u))-1)/
        (prattLabelDepthPhaseStep u:ℂ)^2)) atTop
      (𝓝 (((∑' q,c q:ℝ):ℂ)^2*((2-Real.pi^2/6:ℝ):ℂ))) := by
  have hA := pratt_label_depth_phase_amplitude_limit H c hTc
  have hB := (Complex.continuous_conj.tendsto ((∑' q,c q:ℝ):ℂ)).comp hA
  have hK : Tendsto (fun u=> (prattLabelDepthMixedKernel (prattLabelDepthPhaseStepZ u)
      (star (prattLabelDepthPhaseStepZ u))-1)/(prattLabelDepthPhaseStep u:ℂ)^2)
      atTop (𝓝 ((2-Real.pi^2/6:ℝ):ℂ)) := by
    simp_rw [pratt_label_depth_phase_stepZ_conj]
    exact pratt_label_depth_covariance_kernel_limit.comp pratt_label_depth_phase_step_punctured
  simpa only [Function.comp_apply,←Complex.star_def,Complex.conj_ofReal,←pratt_label_depth_amplitude_conj,
    ←pow_two,mul_one] using ((hA.mul hB).mul pratt_label_depth_phase_diagonal_power_limit).mul hK

#print axioms pratt_labels_depth_phase_variance_model_limit
end
end Pratt
