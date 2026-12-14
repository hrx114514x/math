import Suite.PrattV40QuantitativeMultiWindowCondition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

/-- Sum the actual §5 exponentially cheap bad-prefix charges over all
candidate groups. The very weak counting condition k≤n suffices. -/
theorem multi_bad_prefix_budget_vanish (eta δ : ℝ) (heta : 4*eta < 1/30) (hδ : 0 < δ) :
    ∀ᶠ n : ℝ in atTop, ∀ {ι : Type*} (I : Finset ι) (s : ι → ℝ),
      (I.card:ℝ) ≤ n → (∀ i ∈ I, n ≤ s i) →
      (∑ i ∈ I, 2*Real.exp ((4*eta-1/30)*s i)) ≤ δ := by
  let c := 1/30-4*eta
  have hc : 0 < c := by dsimp [c]; linarith
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  have He := H.eventually (gt_mem_nhds (show (0:ℝ)<δ/2 by linarith))
  filter_upwards [eventually_ge_atTop (1:ℝ),He] with n hn hh
  intro ι I s hI hS
  have h : n*Real.exp (-c*n) < δ/2 := by simpa only [Real.rpow_one] using hh
  have hterm (i : ι) (hi : i ∈ I) :
      2*Real.exp ((4*eta-1/30)*s i) ≤ 2*Real.exp (-c*n) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hS i hi) hc.le
    dsimp [c] at *
    linarith
  calc
    _ ≤ ∑ _i ∈ I, 2*Real.exp (-c*n) := Finset.sum_le_sum hterm
    _ = (I.card:ℝ)*(2*Real.exp (-c*n)) := by simp [nsmul_eq_mul]
    _ ≤ n*(2*Real.exp (-c*n)) := mul_le_mul_of_nonneg_right hI (by positivity)
    _ = 2*(n*Real.exp (-c*n)) := by ring
    _ ≤ _ := (mul_lt_mul_of_pos_left h (by norm_num : 0<(2:ℝ))).le.trans_eq (by ring)

/-- Actual finite multiscale block assembly: overlap-safe bad window
charges plus the selected-pivot gap, with all probability operations
on the genuine normalized smooth histories. -/
theorem actual_multi_final_finite_assembly {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (W : Finset (SmoothHistory P hP k b))
    (F : ∀ u : SmoothHistory P hP k b,
      Finset (SmoothHistory P hP m (smoothHistoryEndpoint hP k b u)))
    (X : Finset (SmoothHistory P hP (m+k) b))
    {ι : Type*} (I : Finset ι) (B : ι → Finset (SmoothHistory P hP k b))
    (hX : ∀ t ∈ X, let p := splitSmoothHistory hP m k b t; p.1 ∈ W ∧ p.2 ∈ F p.1)
    (β : ι → ℝ≥0∞) (hBudget : (∑ i ∈ I, β i) ≤ ENNReal.ofReal (1/67108864))
    (hBad : ∀ i ∈ I, (∑ t ∈ B i,smoothHistoryWeight hP k b t) ≤ β i)
    (hGood : ∀ t ∈ W, t ∉ I.biUnion B →
      (∑ u ∈ F t,smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b t) u) ≤
        ENNReal.ofReal (1-1/33554432)) :
    (∑ t ∈ X,smoothHistoryWeight hP (m+k) b t) ≤ ENNReal.ofReal (1-1/67108864) := by
  have hBu := (actual_overlapping_window_union_bound hP k b I B β hBad).trans hBudget
  have hSub : W.filter (fun t => t ∈ I.biUnion B) ⊆ I.biUnion B :=
    fun t ht => (Finset.mem_filter.mp ht).2
  have hBu' := (Finset.sum_le_sum_of_subset (f := smoothHistoryWeight hP k b) hSub).trans hBu
  refine (actual_pivot_full_block_bound hP m k b W F X (fun t => t ∈ I.biUnion B)
    (ENNReal.ofReal (1-1/33554432)) (ENNReal.ofReal (1/67108864)) hX ?_ hGood).trans ?_
  · convert hBu' using 2
    ext t
    simp only [Finset.mem_filter]
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

#print axioms multi_bad_prefix_budget_vanish
#print axioms actual_multi_final_finite_assembly
end
end QuantitativePratt

