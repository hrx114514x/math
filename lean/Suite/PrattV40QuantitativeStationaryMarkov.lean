import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

namespace QuantitativePratt
open MeasureTheory
open scoped ENNReal BigOperators

/-- Measure-theoretic Markov union step for the original four light
inequalities, applicable also to the infinite-coordinate kernel. -/
theorem show_light_from_integrable_costs {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (cost : ι → Ω → ℝ≥0∞) (B : ι → ℝ≥0∞)
    (hm : ∀ i, Measurable (cost i)) (hB : ∀ i, B i ≠ 0) (hB' : ∀ i, B i ≠ ∞) :
    1 ≤ μ {x | ∀ i, cost i x ≤ B i} +
      ∑ i, (∫⁻ x, cost i x ∂μ) / B i := by
  classical
  let S : Set Ω := {x | ∀ i, cost i x ≤ B i}
  have hs : MeasurableSet S := by
    have hEq : S = ⋂ i, {x | cost i x ≤ B i} := by ext x; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter (fun i => measurableSet_le (hm i) measurable_const)
  have hsub : Sᶜ ⊆ ⋃ i, {x | B i ≤ cost i x} := by
    intro x hx
    change ¬ (∀ i, cost i x ≤ B i) at hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact Set.mem_iUnion.mpr ⟨i, le_of_lt (lt_of_not_ge hi)⟩
  have hfail : μ Sᶜ ≤ ∑ i, (∫⁻ x, cost i x ∂μ) / B i := by
    apply (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
    exact Finset.sum_le_sum (fun i _ => meas_ge_le_lintegral_div (hm i).aemeasurable (hB i) (hB' i))
  rw [← prob_add_prob_compl (μ := μ) hs]
  exact add_le_add_left hfail _

/-- Contradiction used in the manuscript's no-finite-cost stationary
theorem once the actual local obstruction and small Markov ratios are
available. This does not assume a finite state space. -/
theorem stationary_light_obstruction_contradiction {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (cost : ι → Ω → ℝ≥0∞) (B : ι → ℝ≥0∞) (δ : ℝ≥0∞)
    (hm : ∀ i, Measurable (cost i)) (hB : ∀ i, B i ≠ 0) (hB' : ∀ i, B i ≠ ∞)
    (hδ : δ ≤ 1) (hlocal : μ {x | ∀ i, cost i x ≤ B i} ≤ 1-δ)
    (havg : (∑ i, (∫⁻ x, cost i x ∂μ) / B i) < δ) : False := by
  have h := show_light_from_integrable_costs μ cost B hm hB hB'
  have hh : (1-δ : ℝ≥0∞) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) tsub_le_self
  have h1 := ENNReal.add_lt_add_left hh havg
  rw [tsub_add_cancel_of_le hδ] at h1
  exact (not_lt_of_ge (h.trans (add_le_add_right hlocal _))) h1

#print axioms show_light_from_integrable_costs
#print axioms stationary_light_obstruction_contradiction
end QuantitativePratt
