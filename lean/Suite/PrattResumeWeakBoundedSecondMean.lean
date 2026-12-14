import Suite.PrattResumeWeakMomentTail
import Mathlib.MeasureTheory.Measure.Portmanteau
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 1700000

def prattLinearClip (R : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>max (-|R|) (min |R| x))
    (continuous_const.max (continuous_const.min continuous_id)) |R| (fun x=>by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg R)) (min_le_left _ _)⟩)

theorem pratt_linear_clip_integrable (μ : ProbabilityMeasure ℝ) (R : ℝ) :
    Integrable (prattLinearClip R) (μ:Measure ℝ) := by
  apply (integrable_const |R|).mono' (prattLinearClip R).continuous.measurable.aestronglyMeasurable
  filter_upwards with x
  change ‖max (-|R|) (min |R| x)‖≤|R|
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg R)) (min_le_left _ _)⟩

theorem pratt_linear_clip_point_error (R x : ℝ) (hR : 0<R) :
    |x-prattLinearClip R x|≤x^2/R := by
  change |x-max (-|R|) (min |R| x)|≤x^2/R
  rw [abs_of_pos hR]
  by_cases hx : x≤R
  · rw [min_eq_right hx]
    by_cases h : -R≤x
    · rw [max_eq_right h,sub_self,abs_zero]
      positivity
    · push_neg at h
      rw [max_eq_left h.le,abs_of_neg (by linarith)]
      apply (le_div_iff₀ hR).mpr
      have hB := mul_nonneg (show 0≤-x by linarith) (show 0≤-x-R by linarith)
      nlinarith only [hB,sq_nonneg R]
  · push_neg at hx
    rw [min_eq_left hx.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
    apply (le_div_iff₀ hR).mpr
    nlinarith only [mul_nonneg (show 0≤x by linarith) (sub_nonneg.mpr hx.le),sq_nonneg R]

theorem pratt_weak_mean_of_second_bound (μ : ℕ→ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (C : ℝ) (hC : 0≤C)
    (hW : Tendsto μ atTop (𝓝 ν)) (hQμ : ∀ n,Integrable (fun x : ℝ=>x^2) (μ n:Measure ℝ))
    (hQν : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (hB : ∀ᶠ n in atTop,(∫ x : ℝ,x^2 ∂(μ n:Measure ℝ))≤C)
    (hN : (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))≤C) :
    Tendsto (fun n=>∫ x : ℝ,x ∂(μ n:Measure ℝ)) atTop (𝓝 (∫ x : ℝ,x ∂(ν:Measure ℝ))) := by
  have hError (p : ProbabilityMeasure ℝ) (hp : Integrable (fun x : ℝ=>x^2) (p:Measure ℝ))
      (R : ℝ) (hR : 0<R) :
      |(∫ x : ℝ,x ∂(p:Measure ℝ))-(∫ x,prattLinearClip R x ∂(p:Measure ℝ))|≤
        (∫ x : ℝ,x^2 ∂(p:Measure ℝ))/R := by
    have H : Integrable (fun x : ℝ=>x) (p:Measure ℝ) := by
      refine ((integrable_const (1:ℝ)).add hp).mono' measurable_id.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      change |x|≤1+x^2
      have h := sq_nonneg (|x|-1/2)
      nlinarith only [h,sq_abs x]
    rw [←integral_sub H (pratt_linear_clip_integrable p R),←Real.norm_eq_abs,←integral_div]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono ((H.sub (pratt_linear_clip_integrable p R)).norm) (hp.div_const _) (fun x=>by
      rw [Real.norm_eq_abs]
      exact pratt_linear_clip_point_error R x hR)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R : ℝ := 1+3*C/ε
  have hR : 0<R := by unfold R; positivity
  have hTail : C/R≤ε/3 := by
    apply (div_le_iff₀ hR).mpr
    change C≤(ε/3)*(1+3*C/ε)
    rw [show (ε/3)*(1+3*C/ε)=ε/3+C by field_simp [hε.ne'] <;> ring]
    linarith
  have hEnd := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW (prattLinearClip R)).eventually
    (Metric.ball_mem_nhds _ (show 0<ε/3 by positivity))
  filter_upwards [hB,hEnd] with n hn hC'
  rw [Real.dist_eq] at hC'
  rw [Real.dist_eq]
  have hA := (hError (μ n) (hQμ n) R hR).trans ((div_le_div_of_nonneg_right hn hR.le).trans hTail)
  have hB := (hError ν hQν R hR).trans ((div_le_div_of_nonneg_right hN hR.le).trans hTail)
  have S₁ := abs_sub_le (∫ x : ℝ,x ∂(μ n:Measure ℝ))
    (∫ x,prattLinearClip R x ∂(μ n:Measure ℝ)) (∫ x : ℝ,x ∂(ν:Measure ℝ))
  have S₂ := abs_sub_le (∫ x,prattLinearClip R x ∂(μ n:Measure ℝ))
    (∫ x,prattLinearClip R x ∂(ν:Measure ℝ)) (∫ x : ℝ,x ∂(ν:Measure ℝ))
  have hBr : |(∫ x,prattLinearClip R x ∂(ν:Measure ℝ))-(∫ x : ℝ,x ∂(ν:Measure ℝ))|≤ε/3 := by
    rwa [abs_sub_comm]
  linarith only [S₁,S₂,hA,hBr,hC']

/-- The limit of a weakly convergent sequence of probability measures
with eventually bounded second moments inherits that bound and
quadratic integrability. -/
theorem pratt_weak_limit_inherits_second_bound (μ : ℕ→ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (C : ℝ) (hC : 0≤C)
    (hW : Tendsto μ atTop (𝓝 ν))
    (hQ : ∀ n, Integrable (fun x : ℝ=>x^2) (μ n:Measure ℝ))
    (hB : ∀ᶠ n in atTop,(∫ x : ℝ,x^2 ∂(μ n:Measure ℝ))≤C) :
    Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ) ∧ (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))≤C := by
  have low := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=(ν:Measure ℝ)) (μs:=fun n=>(μ n:Measure ℝ)) (f:=fun x : ℝ=>x^2)
    (continuous_id.pow 2) (fun x=>sq_nonneg x)
    (fun _ hg=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hW hg)
  have hi : ∀ᶠ n in atTop, (∫⁻ x : ℝ,ENNReal.ofReal (x^2) ∂(μ n:Measure ℝ))≤ENNReal.ofReal C := by
    filter_upwards [hB] with n hn
    rw [←ofReal_integral_eq_lintegral_ofReal (hQ n) (Eventually.of_forall (fun x=>sq_nonneg x))]
    exact ENNReal.ofReal_le_ofReal hn
  have high := liminf_le_liminf hi
  rw [liminf_const] at high
  have L := low.trans high
  have Q : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ) :=
    ⟨(continuous_id.pow 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>sq_nonneg x)).2
          (L.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨Q,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal Q (Eventually.of_forall (fun x=>sq_nonneg x))] at L
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 L

#print axioms pratt_weak_mean_of_second_bound
#print axioms pratt_weak_limit_inherits_second_bound
end
end Pratt
