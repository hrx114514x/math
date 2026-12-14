import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1700000

def prattSquareClip (R : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>min (x^2) (R^2))
    ((continuous_pow 2).min continuous_const) (R^2) (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg x) (sq_nonneg R))]
      exact min_le_right _ _)

theorem pratt_square_clip_integrable (μ : ProbabilityMeasure ℝ) (R : ℝ) :
    Integrable (prattSquareClip R) (μ:Measure ℝ) := by
  apply (integrable_const (R^2)).mono' (prattSquareClip R).continuous.measurable.aestronglyMeasurable
  filter_upwards with x
  change ‖min (x^2) (R^2)‖≤R^2
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
  exact min_le_right _ _

theorem pratt_square_clip_tendsto (μ : ProbabilityMeasure ℝ)
    (hQ : Integrable (fun x : ℝ=>x^2) (μ:Measure ℝ)) :
    Tendsto (fun k : ℕ=>∫ x,prattSquareClip (k:ℝ) x ∂(μ:Measure ℝ))
      atTop (𝓝 (∫ x : ℝ,x^2 ∂(μ:Measure ℝ))) := by
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun x : ℝ=>x^2)
  · exact fun k=>(prattSquareClip (k:ℝ)).continuous.measurable.aestronglyMeasurable
  · exact hQ
  · intro k
    filter_upwards with x
    change ‖min (x^2) ((k:ℝ)^2)‖≤x^2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg x) (sq_nonneg (k:ℝ)))]
    exact min_le_left _ _
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    have h := tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [h.eventually (eventually_ge_atTop |x|)] with k hk
    change x^2=min (x^2) ((k:ℝ)^2)
    rw [min_eq_left ((sq_abs x).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hk 2))]

theorem pratt_weak_second_moment_tail_uniform {ι : Type*} {l : Filter ι} (μ : ι→ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ)
    (hW : Tendsto μ l (𝓝 ν))
    (hQμ : ∀ n,Integrable (fun x : ℝ=>x^2) (μ n:Measure ℝ))
    (hQν : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (hQ : Tendsto (fun n=>∫ x : ℝ,x^2 ∂(μ n:Measure ℝ)) l
      (𝓝 (∫ x : ℝ,x^2 ∂(ν:Measure ℝ)))) :
    ∀ ε : ℝ,0<ε→∃ R : ℝ,0<R ∧ ∀ᶠ n in l,
      (∫ x in {x : ℝ | 2*R≤|x|},x^2 ∂(μ n:Measure ℝ))≤ε ∧
      (∫ x in {x : ℝ | 2*R≤|x|},x^2 ∂(ν:Measure ℝ))≤ε := by
  intro ε hε
  have hC := (tendsto_const_nhds.sub (pratt_square_clip_tendsto ν hQν) :
    Tendsto (fun k : ℕ=>(∫ x : ℝ,x^2 ∂(ν:Measure ℝ))-
      (∫ x,prattSquareClip (k:ℝ) x ∂(ν:Measure ℝ))) atTop
      (𝓝 ((∫ x : ℝ,x^2 ∂(ν:Measure ℝ))-(∫ x : ℝ,x^2 ∂(ν:Measure ℝ)))))
  rw [sub_self] at hC
  obtain ⟨k,hk,hδ⟩:=(hC.eventually (Iio_mem_nhds (show 0<ε/4 by positivity))).and
      (eventually_ge_atTop (1:ℕ)) |>.exists |>.imp fun k h=>And.symm h
  let R := (k:ℝ)
  have hR : 0<R := by
    change (0:ℝ)<(k:ℝ)
    exact_mod_cast (show 0<k by omega)
  let T := {x : ℝ | 2*R≤|x|}
  have hT : MeasurableSet T := (isClosed_le continuous_const continuous_abs).measurableSet
  have hPoint (x : ℝ) : T.indicator (fun x : ℝ=>x^2) x≤2*(x^2-prattSquareClip R x) := by
    by_cases h : x∈T
    · rw [indicator_of_mem h]
      change 2*R≤|x| at h
      have H := pow_le_pow_left₀ (show (0:ℝ)≤2*R by positivity) h 2
      rw [sq_abs] at H
      change x^2≤2*(x^2-min (x^2) (R^2))
      linarith only [show 4*R^2≤x^2 by nlinarith only [H],min_le_right (x^2) (R^2),sq_nonneg R]
    · rw [indicator_of_not_mem h]
      change 0≤2*(x^2-min (x^2) (R^2))
      linarith only [min_le_left (x^2) (R^2)]
  have hDom (p : ProbabilityMeasure ℝ) (hp : Integrable (fun x : ℝ=>x^2) (p:Measure ℝ)) :
      (∫ x in T,x^2 ∂(p:Measure ℝ))≤2*((∫ x : ℝ,x^2 ∂(p:Measure ℝ))-
        (∫ x,prattSquareClip R x ∂(p:Measure ℝ))) := by
    rw [←integral_indicator hT,←integral_sub hp (pratt_square_clip_integrable p R),←integral_const_mul]
    exact integral_mono (hp.indicator hT) ((hp.sub (pratt_square_clip_integrable p R)).const_mul _) hPoint
  have hTend := hQ.sub (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hW (prattSquareClip R))
  have hEv := hTend.eventually (Iio_mem_nhds (show
      (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))-(∫ x,prattSquareClip R x ∂(ν:Measure ℝ))<ε/2 by
        linarith only [show (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))-
          (∫ x,prattSquareClip R x ∂(ν:Measure ℝ))<ε/4 from hδ,hε]))
  refine ⟨R,hR,?_⟩
  filter_upwards [hEv] with n hn
  exact ⟨(hDom (μ n) (hQμ n)).trans (by linarith only [show
    (∫ x : ℝ,x^2 ∂(μ n:Measure ℝ))-(∫ x,prattSquareClip R x ∂(μ n:Measure ℝ))<ε/2 from hn]),
    (hDom ν hQν).trans (by linarith only [show
      (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))-(∫ x,prattSquareClip R x ∂(ν:Measure ℝ))<ε/4 from hδ,hε])⟩

#print axioms pratt_weak_second_moment_tail_uniform
end
end Pratt
