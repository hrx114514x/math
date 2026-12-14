import Suite.PrattV40QuantitativeProjectedExtraMarks
import Suite.PrattV40QuantitativeElementaryActualBadGrid
import Suite.PrattV40QuantitativeActualCompleteAssignmentBudget
import Suite.PrattV40QuantitativeActualTargetGroupBudgets
import Suite.PrattV40QuantitativeActualTargetUnionSetup

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

def sourceBadProjectedPivotPredicate {L : Finset ℕ} (n k i : ℕ) (hn : 0 < n) (hi : i < k)
    (U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
    (M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2))
    (a : SourceBadPivotAssignments L (sourceTargetPrimeInterval n) i)
    (x : TargetDigitGrid (sourceTargetPrimeInterval n i)) : Prop :=
  let T := sourceTargetPrimeInterval n i
  let C := (T.card+7)/8
  sourceGridSingleBad T C (sourceProjectedSingleMarks n k i hi (U a.1)) x ∨
  sourceGridSingleBad T C (sourceProjectedExtraMarks n k i hn hi (M a.1) a.2) x ∨
  sourceGridMatchingBad T C (sourceLocalOrderedPrimePairs T)
    (sourceProjectedPairMarks n k i hi (M a.1)) x

set_option maxHeartbeats 600000 in
/-- Actual source exceptional vectors for one dynadic group, unioned
over all complete low and earlier assignments. -/
theorem source_projected_bad_pivot_set_card :
    ∀ᶠ n : ℕ in atTop, ∀ (μ : ℝ), 1/2 ≤ μ → μ ≤ Real.sqrt (Real.log n) →
      let k := ⌈μ⌉₊
      ∀ (i : ℕ) (hi : i < k) (hn : 0 < n) (L : Finset ℕ)
      [inst : Fintype (Pratt.PrattFKLState L)], (∀ p ∈ L,p.Prime) →
      (∀ p ∈ L,(p:ℝ) ≤ Real.sqrt n) →
      ∀ (U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val))
        (M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
          Finset (Fin e.val.1 × Fin e.val.2)),
      (∀ c,(∑ p : sourceTargetPrimeUnion n k,((U c p).card:ℝ)/p.val) ≤ Real.exp ((5/100)*Real.log n)) →
      (∀ c,(∑ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
        ((M c e).card:ℝ)/((e.val.1:ℝ)*e.val.2)) ≤ Real.exp ((5/100)*Real.log n)) →
      let T := sourceTargetPrimeInterval n i
      let ni := (((1000:ℕ)^i*n:ℕ):ℝ)
      ((sourceExtendedBadAssignmentGrid T (sourceBadProjectedPivotPredicate n k i hn hi U M)).card:ℝ) ≤
        ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-ni/30) := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨z,hz⟩ := eventually_atTop.1 source_three_actual_bad_grid_elementary
  filter_upwards [hc.eventually (eventually_ge_atTop z), eventually_ge_atTop (2:ℕ),
    source_multi_actual_interval_budgets,actual_source_complete_assignment_budget,
    hc.eventually source_extra_mark_fits_factorial_exponent,
    hc.eventually actual_multi_literal_clock_block_length] with n hnZ hn2 hC hA hExtra hScale
  intro μ hμ hμ' k i hi hn L inst hL hSmall U M hU hM T ni
  let nk : ℝ := (((1000:ℕ)^(k-1)*n:ℕ):ℝ)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hni : (n:ℝ) ≤ ni := by
    have P : 1 ≤ (1000:ℕ)^i := one_le_pow₀ (by decide)
    change (n:ℝ) ≤ ((1000^i*n:ℕ):ℝ)
    exact_mod_cast (one_mul n).symm.le.trans (Nat.mul_le_mul_right n P)
  have hnk : 0 < nk := by positivity
  have hTop := (hScale μ hμ hμ').1
  have eN : nk = (1000:ℝ)^(k-1)*n := by dsimp [nk]; push_cast; rfl
  rw [← eN] at hTop
  have hni0 : 0 ≤ ni := hnR.le.trans hni
  have hQ (a : ℕ) (_ : a < i) (p : ℕ) (hp : p ∈ sourceTargetPrimeInterval n a) :=
    mem_sourceTargetPrimeInterval.mp hp
  have hCard := hA i (sourceTargetPrimeInterval n) L hL hSmall hQ
  apply source_extended_bad_assignment_grid_card T ni hCard _ _ hni0
  intro a
  let u := sourceProjectedSingleMarks n k i hi (U a.1)
  let v := sourceProjectedExtraMarks n k i hn hi (M a.1) a.2
  let w := sourceProjectedPairMarks n k i hi (M a.1)
  let E := Real.exp ((5/100)*Real.log n)
  have hE : E ≤ Real.exp ((14/100)*Real.log ni) := by
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_log hnR hni
    have hnlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    linarith
  have hV := (source_projected_extra_mark_energy n k i hn hi (M a.1) a.2 E (hM a.1)).trans
    (hExtra nk ni hni hnk hTop)
  exact hz ni (hnZ.trans hni) T (fun p => (mem_sourceTargetPrimeInterval.mp p.property).1.pos)
    ((T.card+7)/8) u v (sourceLocalOrderedPrimePairs T) (sourceLocalOrderedPrimePairs_distinct T)
    w (hC μ hμ hμ' i hi).2.2
    ((source_projected_single_budget n k i hi (U a.1)).trans ((hU a.1).trans hE))
    hV ((source_projected_internal_pair_budget n k i hi (M a.1)).trans ((hM a.1).trans hE))

#print axioms source_projected_bad_pivot_set_card
end
end QuantitativePratt
