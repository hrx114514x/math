import Suite.PrattResumeLabelWalkProduct
import Suite.PrattResumeLabelMarkovQuantileCost
import Suite.PrattResumeLabelMarkovWordCost
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace Pratt
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2800000

def prattWalkError (c : ℕ→ℝ) (q n : ℕ) (U : ℕ→ℝ) : ℝ :=
  Real.log (Real.log (prattWalkLabel c q (n+1) U:ℝ))-
    Real.log (Real.log (prattWalkLabel c q n U:ℝ))-prattWalkExponential n U

def prattWalkLocalError (c : ℕ→ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  prattLabelQuantileIncrement c r u-(-Real.log (1-u))

def prattWalkLocalCost (c : ℕ→ℝ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (prattLabelWassTDiscrepancy c r t)

theorem pratt_walk_real_error_measurable (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1) (q n : ℕ) :
    Measurable (prattWalkError c q n) := by
  let g (r : ℕ) := Real.log (Real.log (r:ℝ))
  have hG : Measurable g := measurable_of_countable _
  exact ((hG.comp (pratt_walk_label_measurable c h₀ hS (n+1) q)).sub
    (hG.comp (pratt_walk_label_measurable c h₀ hS n q))).sub
    (pratt_walk_exponential_measurable n)

theorem pratt_walk_local_error_measurable (c : ℕ→ℝ) (r : ℕ) (hr : r.Prime)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1) :
    Measurable (prattWalkLocalError c r) := by
  have H₁ : Measurable (prattLabelQuantileIncrement c r) := by
    unfold prattLabelQuantileIncrement prattLabelMarkovQuantile
    exact ((measurable_of_countable (fun k : ℕ=>Real.log (Real.log (k:ℝ)))).comp
      (pratt_uniform_quantile_measurable _ (h₀ r hr) (hS r hr))).sub_const _
  exact H₁.sub ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg)

theorem pratt_walk_error_eq_local (c : ℕ→ℝ) (q n : ℕ) (U : ℕ→ℝ)
    (hq : (prattWalkLabel c q n U).Prime) :
    prattWalkError c q n U=prattWalkLocalError c (prattWalkLabel c q n U) (U n) := by
  unfold prattWalkError prattWalkLocalError prattLabelQuantileIncrement prattWalkExponential
  rw [pratt_walk_label_step,prattWalkNext,if_pos hq]

theorem pratt_walk_single_step_expected_cost (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1)
    (hEdge : ∀ q,q.Prime→∀ r,prattLabelUpwardKernel c q r ≠ 0 → q∈children r ∧ r.Prime)
    (q n : ℕ) (hq : q.Prime) :
    (∫⁻ U,ENNReal.ofReal |prattWalkError c q n U| ∂prattWalkUniformProduct)=
      ∑' w : List ℕ, if w.length=n then prattLabelWeightedWordCost c q (prattWalkLocalCost c) w else 0 := by
  let P (w : List ℕ) := {U : ℕ→ℝ | prattWalkWord c n q U=w}
  let G (r : ℕ) (u : ℝ) := ENNReal.ofReal |prattWalkLocalError c r u|
  let V' (w : List ℕ) (U : ℕ→ℝ) :=
    if w.length=n ∧ prattLabelUpWord q w then
      (P w).indicator (fun U' : ℕ→ℝ=>G (w.getLastD q) (U' n)) U
    else 0
  have hMeas (w : List ℕ) : Measurable (V' w) := by
    by_cases H : w.length=n ∧ prattLabelUpWord q w
    · have hr := pratt_label_up_word_last_prime q hq w H.2
      have HG : Measurable (G (w.getLastD q)) :=
        (continuous_abs.measurable.comp (pratt_walk_local_error_measurable c _ hr h₀ hS)).ennreal_ofReal
      rw [show V' w = (P w).indicator (fun U' : ℕ→ℝ=>G (w.getLastD q) (U' n)) from
        funext (fun _=>if_pos H)]
      exact (HG.comp (measurable_pi_apply n)).indicator (pratt_walk_word_fiber_measurable c h₀ hS n q w)
    · rw [show V' w = (fun _ : ℕ→ℝ=>(0:ℝ≥0∞)) from funext (fun _=>if_neg H)]
      exact measurable_const
  have hPoint : ∀ᵐ U ∂prattWalkUniformProduct,
      ENNReal.ofReal |prattWalkError c q n U|=∑' w : List ℕ,V' w U := by
    filter_upwards [pratt_walk_uniform_ae] with U hU
    let w := prattWalkWord c n q U
    have hW : w.length=n := pratt_walk_word_length c n q U
    have hUp : prattLabelUpWord q w := pratt_walk_word_is_up c h₀ hS hEdge n q hq U hU
    have hR : (w.getLastD q).Prime := pratt_label_up_word_last_prime q hq w hUp
    rw [tsum_eq_single w]
    · have H : U∈P w := rfl
      unfold V'
      rw [if_pos ⟨hW,hUp⟩,indicator_of_mem H,pratt_walk_error_eq_local c q n U hR]
      rfl
    · intro w' hw
      by_cases H : w'.length=n ∧ prattLabelUpWord q w'
      · have HP : U∉P w' := fun h=>hw h.symm
        unfold V'
        rw [if_pos H,indicator_of_not_mem HP]
      · unfold V'
        rw [if_neg H]
  rw [lintegral_congr_ae hPoint,lintegral_tsum (fun w=>(hMeas w).aemeasurable)]
  apply tsum_congr
  intro w
  by_cases H : w.length=n ∧ prattLabelUpWord q w
  · have hr := pratt_label_up_word_last_prime q hq w H.2
    have hM : Measurable (G (w.getLastD q)) :=
      (continuous_abs.measurable.comp (pratt_walk_local_error_measurable c _ hr h₀ hS)).ennreal_ofReal
    have hMap : (prattWalkUniformProduct.restrict (P w)).map (fun U : ℕ→ℝ=>U n)=
        ENNReal.ofReal (prattLabelUpWordProbability c q w) • prattUnitUniform := by
      unfold P
      rw [←H.1]
      exact pratt_walk_next_coordinate_on_prefix c h₀ hS q hq w H.2
    have hLoc : (∫⁻ u, G (w.getLastD q) u ∂prattUnitUniform)=prattWalkLocalCost c (w.getLastD q) :=
      pratt_label_markov_quantile_cost c _ hr (h₀ _ hr) (hS _ hr)
        (fun r hp=>⟨(hEdge _ hr r hp).2,child_lt (hEdge _ hr r hp).1⟩)
    have HE : V' w=(P w).indicator (fun U' : ℕ→ℝ=>G (w.getLastD q) (U' n)) := funext (fun _=>if_pos H)
    rw [HE,lintegral_indicator (pratt_walk_word_fiber_measurable c h₀ hS n q w)]
    rw [←lintegral_map hM (measurable_pi_apply n),hMap,lintegral_smul_measure,hLoc,if_pos H.1,
      prattLabelWeightedWordCost,if_pos H.2]
    exact smul_eq_mul _ _
  · change (∫⁻ U,V' w U ∂prattWalkUniformProduct)=_
    have HE : V' w=(fun _ : ℕ→ℝ=>(0:ℝ≥0∞)) := funext (fun _=>if_neg H)
    rw [HE,lintegral_zero]
    by_cases HH : w.length=n
    · rw [if_pos HH,prattLabelWeightedWordCost,if_neg (fun h=>H ⟨HH,h⟩)]
    · rw [if_neg HH]

theorem pratt_walk_expected_absolute_errors_summable (c : ℕ→ℝ)
    (h₀ : ∀ q,q.Prime→∀ r,0≤prattLabelUpwardKernel c q r)
    (hS : ∀ q,q.Prime→HasSum (prattLabelUpwardKernel c q) 1)
    (hEdge : ∀ q,q.Prime→∀ r,prattLabelUpwardKernel c q r ≠ 0 → q∈children r ∧ r.Prime)
    (q : ℕ) (hq : q.Prime)
    (hBudget : (∑' w,prattLabelWeightedWordCost c q (prattWalkLocalCost c) w)<⊤) :
    (∑' n,∫⁻ U,ENNReal.ofReal |prattWalkError c q n U| ∂prattWalkUniformProduct)<⊤ := by
  simp_rw [pratt_walk_single_step_expected_cost c h₀ hS hEdge q _ hq]
  rw [ENNReal.tsum_comm]
  have H (w : List ℕ) : (∑' n,if w.length=n then
      prattLabelWeightedWordCost c q (prattWalkLocalCost c) w else 0)=
        prattLabelWeightedWordCost c q (prattWalkLocalCost c) w := by
    rw [tsum_eq_single w.length]
    · exact if_pos rfl
    · intro n hn
      exact if_neg (Ne.symm hn)
  simpa only [H] using hBudget

#print axioms pratt_walk_single_step_expected_cost
#print axioms pratt_walk_expected_absolute_errors_summable
end
end Pratt
