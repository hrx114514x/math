import Suite.PrattResumeLabelMarkovQuantileStep
import Suite.PrattResumeLabelQuantileLayerCake
import Suite.PrattResumeLabelWassSummableSource

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2200000

/-- Exact single-step common-uniform quantile coupling cost for the
genuine prime transition. Full independent paths are separate. -/
theorem pratt_label_markov_quantile_cost (c : ℕ→ℝ) (q : ℕ) (hq : q.Prime)
    (h₀ : ∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : HasSum (prattLabelUpwardKernel c q) 1)
    (hP : ∀ r : ℕ, prattLabelUpwardKernel c q r ≠ 0 → r.Prime ∧ q < r) :
    (∫⁻ u in Ioo (0:ℝ) 1,ENNReal.ofReal
      |prattLabelQuantileIncrement c q u-(-Real.log (1-u))|)
       = ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassTDiscrepancy c q t) := by
  let U := Ioo (0:ℝ) 1
  let A := prattLabelQuantileIncrement c q
  let B (u : ℝ) := -Real.log (1-u)
  let p := prattLabelUpwardKernel c q
  have hA : Measurable A := by
    unfold A prattLabelQuantileIncrement prattLabelMarkovQuantile
    exact ((measurable_of_countable (fun r : ℕ=>Real.log (Real.log (r:ℝ)))).comp
      (pratt_uniform_quantile_measurable p h₀ hS)).sub_const _
  have hB : Measurable B :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
  have hA₀ (u : ℝ) (hu : u∈U) : 0≤A u := by
    have HH := hP _ (ne_of_gt (pratt_discrete_quantile_positive_support p h₀ hS u hu))
    unfold A prattLabelQuantileIncrement prattLabelMarkovQuantile prattUniformQuantile
    rw [if_pos hu.2]
    have HqLog : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have Hln : Real.log (q:ℝ)≤Real.log (prattDiscreteQuantile p u:ℝ) :=
      Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast HH.2.le)
    exact sub_nonneg.mpr (Real.log_le_log HqLog Hln)
  have hB₀ (u : ℝ) (hu : u∈U) : 0≤B u := by
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1]))
  change (∫⁻ u in U,ENNReal.ofReal |A u-B u|)=_
  rw [pratt_quantile_layer_cake A B hA hB hA₀ hB₀]
  refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall ?_)
  intro t ht
  let N := ⌊Real.exp (Real.exp t*Real.log (q:ℝ))⌋₊
  let a := prattDiscreteCDF p N
  let b := 1-Real.exp (-t)
  let I := Ioo a 1
  let J := Ioo b 1
  have hI : {u : ℝ | u∈U ∧ t<A u}=I :=
    pratt_label_markov_quantile_threshold c q hq h₀ hS (fun r hr=>(hP r hr).1) t
  have hJ : {u : ℝ | u∈U ∧ t<B u}=J := pratt_exponential_quantile_uniform_upper t ht.le
  have hS₁ : MeasurableSet ((I \ J)∪(J \ I)) :=
    (measurableSet_Ioo.diff measurableSet_Ioo).union (measurableSet_Ioo.diff measurableSet_Ioo)
  have hS₂ : (I \ J)∪(J \ I)⊆U := by
    intro u hu
    rw [←hI,←hJ] at hu
    rcases hu with H|H <;> exact H.1.1
  have hEq : ∀ᵐ u ∂volume, u∈U →
      prattThresholdMismatch A B u t=((I \ J)∪(J \ I)).indicator (fun _=>(1:ℝ≥0∞)) u := by
    apply Eventually.of_forall
    intro u hu
    have HI : u∈I ↔ t<A u := by rw [←hI]; simp [hu]
    have HJ : u∈J ↔ t<B u := by rw [←hJ]; simp [hu]
    have E : u∈(I \ J)∪(J \ I) ↔ (t<A u ∧ B u≤t) ∨ (t<B u ∧ A u≤t) := by
      simp [HI,HJ,not_lt]
    unfold prattThresholdMismatch
    by_cases H : u∈(I \ J)∪(J \ I)
    · rw [indicator_of_mem H,if_pos (E.mp H)]
    · rw [indicator_of_not_mem H,if_neg (fun h=>H (E.mpr h))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hEq,lintegral_indicator hS₁,lintegral_const,one_mul,
    Measure.restrict_restrict hS₁,Measure.restrict_apply_univ,inter_eq_left.mpr hS₂]
  have ha : a≤1 :=
    (hS.summable.sum_le_tsum (Finset.range _) (fun r _=>h₀ r)).trans_eq hS.tsum_eq
  have hb : b≤1 := by unfold b; linarith [Real.exp_pos (-t)]
  rw [pratt_nested_upper_interval_mismatch a b ha hb]
  apply congrArg ENNReal.ofReal
  have H := pratt_label_markov_quantile_CDF_tail c q (Real.exp t*Real.log (q:ℝ)) hS
  change 1-a=prattLabelCProgressionTail c (Real.exp t*Real.log (q:ℝ)) q/c q at H
  unfold prattLabelWassTDiscrepancy
  rw [show a-b=-(prattLabelCProgressionTail c (Real.exp t*Real.log (q:ℝ)) q/c q-Real.exp (-t)) by
    unfold b
    linarith,abs_neg]

#print axioms pratt_label_markov_quantile_cost
end
end Pratt
